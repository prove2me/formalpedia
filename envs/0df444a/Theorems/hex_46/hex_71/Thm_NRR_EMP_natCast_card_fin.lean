-- Prove2me | Theorems.hex_46.hex_71.Thm_NRR_EMP_natCast_card_fin
-- name    : NRR.EMP.natCast_card_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:36:04.770387+00:00
-- url     : https://prove2.me/theorems/46711a35-7e91-4712-88b8-95bb0c68952e
-- title:
--   EMP: nat Cast card fin
-- statement:
--   `Nat.cast` of the `Fin n` cardinality equals `(n : ℝ)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightSpace.lean#L104-L105
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightSpace.lean#L104-L105

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.natCast_card_fin : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by sorry
