-- Prove2me | Theorems.hex_25.hex_ba.Thm_NRR_FoxNeuwirth_reference_zero_in_full_permutation_orbit
-- name    : NRR.FoxNeuwirth.reference_zero_in_full_permutation_orbit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:26:24.922303+00:00
-- url     : https://prove2.me/theorems/25ba4b09-91d7-5ba4-9295-0f91684460fd
-- title:
--   Fox Neuwirth: reference zero in full permutation orbit
-- statement:
--   Every reference zero is in the full-permutation orbit of the distinguished zero.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceZero.lean#L102-L122
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceZero.lean#L102-L122

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.reference_zero_in_full_permutation_orbit
    (hp : Nat.Prime p) (z : FoxNeuwirthTopCellModelPoint p)
    (hz : FoxNeuwirthTopCellModelPoint.reference hp z = 0) :
    ∃ sigma : Equiv.Perm (Fin p),
      z = relabelPoint sigma (referenceZeroRepresentative hp) := by sorry
