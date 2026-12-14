import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace OddDigits
open Finset

def digits (m t : ℕ) := ∑ j ∈ range t, if m / 2^j % 2 = 1 then 3^j else 0
def code (m : ℕ) := digits m (m+1)

theorem stable (m t : ℕ) (h : m ≤ t) : digits m t = digits m m := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t h ih =>
    have hz := Nat.div_eq_of_lt (lt_of_le_of_lt h (Nat.lt_two_pow_self (n := t)))
    unfold digits at *
    rw [sum_range_succ, ih, hz]
    simp

theorem code_step (m : ℕ) : code m = m % 2 + 3 * code (m/2) := by
  have h : digits (m/2) m = code (m/2) :=
    (stable _ _ (by omega)).trans (stable _ _ (by omega)).symm
  change digits m (m+1) = _
  rw [← h]
  unfold digits
  rw [sum_range_succ', mul_sum, add_comm]
  congr 1
  · simp
    split <;> omega
  · apply sum_congr rfl
    intro j _
    rw [pow_succ', ← Nat.div_div_eq_div_mul, pow_succ']
    split <;> simp

theorem code_zero : code 0 = 0 := by decide

theorem range_step (n : ℕ) :
    (∃ m, n = code m) ↔ n % 3 ≠ 2 ∧ ∃ m, n / 3 = code m := by
  constructor
  · rintro ⟨m,rfl⟩
    rw [code_step m]
    exact ⟨by omega, m/2, by omega⟩
  · rintro ⟨h,m,hm⟩
    refine ⟨2*m+n%3, ?_⟩
    rw [code_step, show (2*m+n%3)/2 = m by omega]
    omega

end OddDigits
