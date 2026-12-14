import OddSeries
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

namespace OddDigits
open PowerSeries

theorem classify (A : PS) (hz : constantCoeff A = 1) (he : A ^ 2 - A = X) (n : ℕ) :
    coeff (n+1) A = 1 ↔ ∃ m, n = 3 * code m := by
  let D := A + A - 1
  have hd : constantCoeff D = 1 := by simp [D,hz]
  have h3 : (3 : PS) = 0 := by
    rw [← map_ofNat C 3, show (3 : ZMod 3) = 0 by decide, map_zero]
  have hs : D ^ 2 = 1 + X := by
    unfold D
    linear_combination he + (A ^ 2 - A) * h3
  let B := invOfUnit D 1
  have hb : D * B = 1 := mul_invOfUnit D 1 hd
  have hb0 : constantCoeff B = 1 := by simp [B,constantCoeff_invOfUnit]
  have hr : B = (1 + X) * B ^ 3 := by
    rw [← hs]
    calc
      B = (D * B) ^ 2 * B := by rw [hb]; ring
      _ = _ := by ring
  have ht : D = (1 + X) * B := by
    rw [← hs, sq, mul_assoc, hb, mul_one]
  have hc := congrArg (coeff (n+1)) ht
  simp [D,add_mul,coeff_one] at hc
  rw [← adjacent, ← (indicator B hr hb0 n).2, ← (indicator B hr hb0 (n+1)).2]
  have facts : ∀ x y z : ZMod 3, (y = 0 ∨ y = 1) → (z = 0 ∨ z = 1) →
      x+x = z+y → (x = 1 ↔ y = 1 ∧ z = 1) := by decide
  exact facts _ _ _ (indicator B hr hb0 n).1 (indicator B hr hb0 (n+1)).1 hc

end OddDigits
