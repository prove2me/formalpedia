-- Prove2me | Theorems.hex_3d.hex_04.Thm_NRR_FoxNeuwirth_referenceOrbitMultiplicity_eq_one
-- name    : NRR.FoxNeuwirth.referenceOrbitMultiplicity_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:26:28.788264+00:00
-- url     : https://prove2.me/theorems/3d04fdb0-6986-521c-b02f-528ecd633d55
-- title:
--   Fox Neuwirth: reference Orbit Multiplicity eq one
-- statement:
--   For two labels the selected symmetry group is the full group, so the reference zero set has one
--   orbit.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceZero.lean#L130-L134
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceZero.lean#L130-L134

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.referenceOrbitMultiplicity_eq_one
    (hp : Nat.Prime p) (h2 : p = 2) :
    referenceOrbitMultiplicity hp = 1 := by sorry
