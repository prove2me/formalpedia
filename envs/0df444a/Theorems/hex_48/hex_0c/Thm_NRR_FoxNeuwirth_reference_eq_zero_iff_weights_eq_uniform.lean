-- Prove2me | Theorems.hex_48.hex_0c.Thm_NRR_FoxNeuwirth_reference_eq_zero_iff_weights_eq_uniform
-- name    : NRR.FoxNeuwirth.reference_eq_zero_iff_weights_eq_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:20:43.969854+00:00
-- url     : https://prove2.me/theorems/480c89a0-0ec7-5b20-9444-236b81139284
-- title:
--   Fox Neuwirth: reference eq zero iff weights eq uniform
-- statement:
--   The reference map vanishes exactly at uniform weights.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceZero.lean#L63-L83
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceZero.lean#L63-L83

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.reference_eq_zero_iff_weights_eq_uniform
    (hp : Nat.Prime p) (z : FoxNeuwirthTopCellModelPoint p) :
    FoxNeuwirthTopCellModelPoint.reference hp z = 0 ↔
      z.2 = uniformWeights hp := by sorry
