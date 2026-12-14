-- trureturing-ref: 85ad5796ea58d34bb33c5cfa23dea2cbc6ce6c0c
import Target
import OddBridge

theorem wishpool_solution : wishpool_target_prop := by
  exact ⟨OddDigits.unique, OddDigits.indices⟩
