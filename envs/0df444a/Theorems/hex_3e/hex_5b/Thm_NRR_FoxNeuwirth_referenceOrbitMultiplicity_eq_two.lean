-- Prove2me | Theorems.hex_3e.hex_5b.Thm_NRR_FoxNeuwirth_referenceOrbitMultiplicity_eq_two
-- name    : NRR.FoxNeuwirth.referenceOrbitMultiplicity_eq_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:21:06.163744+00:00
-- url     : https://prove2.me/theorems/3e5b6461-d3d6-562d-8349-226cac6d663b
-- title:
--   Fox Neuwirth: reference Orbit Multiplicity eq two
-- statement:
--   For an odd prime the selected symmetry group is alternating, hence has index two.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceZero.lean#L137-L152
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceZero.lean#L137-L152

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.referenceOrbitMultiplicity_eq_two
    (hp : Nat.Prime p) (h2 : p ≠ 2) :
    referenceOrbitMultiplicity hp = 2 := by sorry
