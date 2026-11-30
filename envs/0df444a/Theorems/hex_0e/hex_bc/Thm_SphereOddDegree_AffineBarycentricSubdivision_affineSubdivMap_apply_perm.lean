-- Prove2me | Theorems.hex_0e.hex_bc.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply_perm
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:31.009996+00:00
-- url     : https://prove2.me/theorems/0ebc37e0-ca9d-5ee1-9320-e86755725953
-- title:
--   Affine Barycentric Subdivision: affine Subdiv Map apply perm
-- statement:
--   Ordered-coordinate formula for one affine barycentric-subdivision chart.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L53-L63
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L53-L63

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

theorem SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply_perm
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (r : Fin (n + 1)) :
    affineSubdivMap n pi x (pi r) =
      ∑ k : Fin (n + 1),
        if r.1 <= k.1 then x k * (k.1 + 1 : Real)⁻¹ else 0 := by sorry
