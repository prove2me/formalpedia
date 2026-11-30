-- Prove2me | Theorems.hex_44.hex_8a.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_perm_ge_of_le
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_perm_ge_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:33:44.633568+00:00
-- url     : https://prove2.me/theorems/448a5aca-c000-557a-a28b-9a88badf8639
-- title:
--   Affine Barycentric Subdivision: affine Subdiv Map perm ge of le
-- statement:
--   Every coordinate weakly before a cut is at least the coordinate at that cut.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L165-L170
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L165-L170

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_perm_ge_of_le
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (r s : Fin (n + 1)) (hsr : s <= r) :
    affineSubdivMap n pi x (pi r) <=
      affineSubdivMap n pi x (pi s) := by sorry
