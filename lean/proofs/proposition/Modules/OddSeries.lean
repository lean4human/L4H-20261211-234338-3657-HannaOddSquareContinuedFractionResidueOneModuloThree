import OddDigits
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Data.ZMod.Basic

namespace OddDigits
open PowerSeries
abbrev PS := PowerSeries (ZMod 3)

theorem cube_coeff (B : PS) (n : ℕ) :
    coeff n (B ^ 3) = if 3 ∣ n then coeff (n / 3) B else 0 := by
  rw [← map_frobenius_expand 3 (by decide), coeff_map, coeff_expand]
  exact (show ∀ x : ZMod 3, x ^ 3 = x by decide) _

theorem recur (B : PS) (h : B = (1 + X) * B ^ 3) (k : ℕ) :
    coeff (k+1) B = if (k+1)%3 = 2 then 0 else coeff ((k+1)/3) B := by
  have e := congrArg (coeff (k+1)) h
  rw [add_mul, one_mul, map_add] at e
  simp [cube_coeff] at e
  rw [e]
  split_ifs <;> first | omega | simp [show k / 3 = (k+1)/3 by omega] | simp

theorem indicator (B : PS) (h : B = (1 + X) * B ^ 3) (hz : constantCoeff B = 1)
    (n : ℕ) : (coeff n B = 0 ∨ coeff n B = 1) ∧
      (coeff n B = 1 ↔ ∃ m, n = code m) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, hz]
      exact ⟨Or.inr rfl, iff_of_true rfl ⟨0,code_zero.symm⟩⟩
    | succ k =>
      have hh := ih ((k+1)/3) (by omega)
      rw [recur B h k, range_step]
      split
      · rename_i eq
        simp [eq]
      · rename_i ne
        simpa [ne] using hh

theorem adjacent (n : ℕ) :
    ((∃ m, n = code m) ∧ ∃ m, n+1 = code m) ↔ ∃ m, n = 3 * code m := by
  rw [range_step n, range_step (n+1)]
  constructor
  · rintro ⟨⟨h,m,hm⟩,hh,_⟩
    exact ⟨m, by omega⟩
  · rintro ⟨m,rfl⟩
    exact ⟨⟨by omega,m,by omega⟩,by omega,m,by omega⟩

end OddDigits
