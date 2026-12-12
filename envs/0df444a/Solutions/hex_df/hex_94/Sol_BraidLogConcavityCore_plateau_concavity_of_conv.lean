-- Prove2me | solution 1 for BraidLogConcavityCore.plateau_concavity_of_conv
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:07:32.046924+00:00
-- url     : https://prove2.me/submissions/2429bd1d-0c63-417c-ba56-0dd905231570

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN
import Theorems.hex_24.hex_77.Thm_BraidLogConcavityCore_sumRange_mul_left
import Theorems.hex_7f.hex_c3.Thm_BraidLogConcavityCore_sumRange_nonneg
import Theorems.hex_5d.hex_65.Thm_BraidLogConcavityCore_sumRange_sub

open BraidLogConcavityCore

theorem solution (u v : Nat → Int) (P k : Nat)
    (hu : ∀ i, i < P - 1 → 0 ≤ u (i + 1))
    (hv : ∀ i, i < P - 1 → 0 ≤ 2 * v (k - (i + 1)) - v (k - 1 - (i + 1)) - v (k + 1 - (i + 1))) :
    0 ≤ 2 * sumRange (fun i => u (i + 1) * v (k - (i + 1))) (P - 1)
        - sumRange (fun i => u (i + 1) * v (k - 1 - (i + 1))) (P - 1)
        - sumRange (fun i => u (i + 1) * v (k + 1 - (i + 1))) (P - 1) := by
  rw [← sumRange_mul_left 2, ← sumRange_sub, ← sumRange_sub]
  apply sumRange_nonneg
  intro i hi
  have hrew : 2 * (u (i + 1) * v (k - (i + 1))) - u (i + 1) * v (k - 1 - (i + 1))
                - u (i + 1) * v (k + 1 - (i + 1))
              = u (i + 1) * (2 * v (k - (i + 1)) - v (k - 1 - (i + 1)) - v (k + 1 - (i + 1))) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_left_comm]
  rw [hrew]
  exact Int.mul_nonneg (hu i hi) (hv i hi)
