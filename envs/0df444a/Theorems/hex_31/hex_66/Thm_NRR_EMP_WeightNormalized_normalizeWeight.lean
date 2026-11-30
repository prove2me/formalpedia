-- Prove2me | Theorems.hex_31.hex_66.Thm_NRR_EMP_WeightNormalized_normalizeWeight
-- name    : NRR.EMP.WeightNormalized_normalizeWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:35:29.877733+00:00
-- url     : https://prove2.me/theorems/31668e4b-7679-4a0b-ab16-e8552b6a7185
-- title:
--   EMP: Weight Normalized normalize Weight
-- statement:
--   **Mean subtraction normalizes.** For `0 < n`, the mean‑subtracted weight vector has
--   zero sum.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightSpace.lean#L77-L85
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightSpace.lean#L77-L85

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.WeightNormalized_normalizeWeight
    (w : Fin n → ℝ) (hn : 0 < n) :
    EMP.WeightNormalized (EMP.normalizeWeight w) := by sorry
