-- Prove2me | Theorems.hex_42.hex_da.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_perm_drop
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_perm_drop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:17:14.644264+00:00
-- url     : https://prove2.me/theorems/42dae2ea-d08c-4180-9311-0c276fab7bfd
-- title:
--   Affine Barycentric Subdivision: affine Subdiv Map perm drop
-- statement:
--   A consecutive ordered-coordinate drop recovers the corresponding source coefficient.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L83-L109
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L83-L109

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

theorem SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_perm_drop
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (r : Fin n) :
    affineSubdivMap n pi x (pi r.castSucc) -
        affineSubdivMap n pi x (pi r.succ) =
      x r.castSucc * (r.1 + 1 : Real)⁻¹ := by sorry
