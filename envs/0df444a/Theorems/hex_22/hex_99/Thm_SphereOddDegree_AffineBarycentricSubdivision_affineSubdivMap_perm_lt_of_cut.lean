-- Prove2me | Theorems.hex_22.hex_99.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_perm_lt_of_cut
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_perm_lt_of_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:22:04.400337+00:00
-- url     : https://prove2.me/theorems/22990684-55b2-5d43-82de-831d3058d237
-- title:
--   Affine Barycentric Subdivision: affine Subdiv Map perm lt of cut
-- statement:
--   Every coordinate strictly after a positive cut is below the coordinate at that cut.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L152-L162
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L152-L162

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

theorem SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_perm_lt_of_cut
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (r : Fin n) (hr : 0 < x r.castSucc)
    (s : Fin (n + 1)) (hrs : r.castSucc < s) :
    affineSubdivMap n pi x (pi s) <
      affineSubdivMap n pi x (pi r.castSucc) := by sorry
