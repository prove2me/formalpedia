-- Prove2me | Theorems.hex_43.hex_a1.Thm_NRR_EMP_normalizeWeight_eq_self_of_normalized
-- name    : NRR.EMP.normalizeWeight_eq_self_of_normalized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:35:54.651899+00:00
-- url     : https://prove2.me/theorems/43a1edd0-b6b6-4742-b5c3-60de291cfdd3
-- title:
--   EMP: normalize Weight eq self of normalized
-- statement:
--   Normalizing an already normalized weight leaves it unchanged.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightSpace.lean#L93-L101
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightSpace.lean#L93-L101

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.normalizeWeight_eq_self_of_normalized
    (w : Fin n → ℝ) (hw : EMP.WeightNormalized w) :
    EMP.normalizeWeight w = w := by sorry
