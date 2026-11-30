-- Prove2me | Theorems.hex_12.hex_b2.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_perm_last
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_perm_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:30.30121+00:00
-- url     : https://prove2.me/theorems/12b2f9bb-6374-5b51-a3ce-2e35bebb97d1
-- title:
--   Affine Barycentric Subdivision: affine Subdiv Map perm last
-- statement:
--   The final ordered coordinate recovers the final source coefficient.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L112-L131
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L112-L131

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

theorem SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_perm_last
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) :
    affineSubdivMap n pi x (pi (Fin.last n)) =
      x (Fin.last n) * (n + 1 : Real)⁻¹ := by sorry
