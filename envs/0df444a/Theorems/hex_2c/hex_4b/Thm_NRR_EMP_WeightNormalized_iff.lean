-- Prove2me | Theorems.hex_2c.hex_4b.Thm_NRR_EMP_WeightNormalized_iff
-- name    : NRR.EMP.WeightNormalized_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:35:07.926082+00:00
-- url     : https://prove2.me/theorems/2c4bdb9a-2449-5985-9d72-57a1490c3938
-- title:
--   EMP: Weight Normalized iff
-- statement:
--   `EMP.WeightNormalized w` unfolds to `∑ i, w i = 0`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightSpace.lean#L59-L60
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightSpace.lean#L59-L60

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.WeightNormalized_iff (w : Fin n → ℝ) :
    EMP.WeightNormalized w ↔ ∑ i, w i = 0 := by sorry
