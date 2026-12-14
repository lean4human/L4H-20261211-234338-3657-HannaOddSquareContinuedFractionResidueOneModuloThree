import OddAlgebra
import D5.S1.Recurrence.Residue.ContinuedFractionOddSquare

namespace OddDigits
open PowerSeries D5.S1.Recurrence.Residue.ContinuedFractionOddSquare

noncomputable def tail (A : PowerSeries ℤ) (depth : ℕ) :=
  Nat.rec (motive := fun _ => ℕ → PowerSeries ℤ)
    (fun _ => A)
    (fun _ previous j =>
      A - C (((2 * j + 1 : ℕ) : ℤ) ^ 2) * X *
        invOfUnit (previous (j + 1)) 1)
    depth

theorem tail_eq (A : PowerSeries ℤ) (d j : ℕ) :
    tail A d j = finiteTail A j d := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih =>
    rw [finiteTail, ← ih]
    rfl

def Defines (A : PowerSeries ℤ) : Prop :=
  constantCoeff A = 1 ∧ ∀ d n : ℕ, n ≤ d + 1 →
    coeff n (1 : PowerSeries ℤ) = coeff n (A - X * invOfUnit (tail A d 1) 1)

theorem unique : ∃! A, Defines A := by
  unfold Defines
  simp only [tail_eq]
  exact ⟨generatingSeries, ⟨generating_equation.1, generating_equation.2.2⟩,
    fun A h => generating_unique A h.1 h.2⟩

theorem quadratic (A : PowerSeries ℤ) (h : Defines A) :
    let F := A.map (Int.castRingHom (ZMod 3))
    constantCoeff F = 1 ∧ F ^ 2 - F = X := by
  let φ := Int.castRingHom (ZMod 3)
  let F := A.map φ
  have hz : constantCoeff F = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, h.1, map_one]
  have eq : (1 : PS) = F - X * invOfUnit F 1 := by
    ext n
    have hc := congrArg φ (h.2 (n+1) n (by omega))
    have ht : constantCoeff (tail A (n+1) 1) = 1 := by
      simp [tail_eq, finiteTail, h.1]
    have hm : (tail A (n+1) 1).map φ = F := by
      rw [tail_eq, finiteTail, map_sub, map_mul, map_mul, map_C,
          show φ (((2 * 1 + 1 : ℕ) : ℤ)^2) = 0 by decide, map_zero, zero_mul, zero_mul, sub_zero]
    rw [← coeff_map, ← coeff_map, map_one, map_sub, map_mul, map_X, map_inverse φ _ ht, hm] at hc
    exact hc
  refine ⟨hz, ?_⟩
  change F ^ 2 - F = X
  linear_combination -F * eq + X * (mul_invOfUnit F 1 hz)

theorem indices (A : PowerSeries ℤ) (h : Defines A) (n : ℕ) (hn : 0 < n) :
    coeff n A % 3 = 1 ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 1 + 3 * digits (k-1) k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨hz, he⟩ := quadratic A h
  have hc := classify _ hz he t
  rw [coeff_map, Int.coe_castRingHom] at hc
  have hr := ZMod.intCast_eq_intCast_iff' (coeff (t+1) A) 1 3
  norm_num at hr
  rw [← hr, hc]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m+1, by omega, Nat.add_comm _ 1⟩
  · rintro ⟨_ | m, hk, ht⟩
    · omega
    · refine ⟨m, ?_⟩
      change t + 1 = 1 + 3 * code m at ht
      omega

end OddDigits
