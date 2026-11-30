-- Prove2me | Theorems.hex_2e.hex_0e.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_perm_last_pos
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_perm_last_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:32:59.08162+00:00
-- url     : https://prove2.me/theorems/2e0eb6f5-608b-5001-8868-95b6dc5292ee
-- title:
--   Affine Barycentric Subdivision: affine Subdiv Map perm last pos
-- statement:
--   A positive final source coefficient makes the final ordered coordinate positive.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L144-L149
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L144-L149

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

theorem SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_perm_last_pos
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (hr : 0 < x (Fin.last n)) :
    0 < affineSubdivMap n pi x (pi (Fin.last n)) := by sorry
