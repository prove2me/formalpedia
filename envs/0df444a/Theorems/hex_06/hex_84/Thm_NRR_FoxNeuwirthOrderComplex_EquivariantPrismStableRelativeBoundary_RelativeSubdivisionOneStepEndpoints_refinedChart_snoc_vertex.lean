-- Prove2me | Theorems.hex_06.hex_84.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepEndpoints_refinedChart_snoc_vertex
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.refinedChart_snoc_vertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:16:56.793358+00:00
-- url     : https://prove2.me/theorems/0684ef79-3f09-5dcf-a97f-2c889431b05a
-- title:
--   Relative Subdivision One Step Endpoints: refined Chart snoc vertex
-- statement:
--   Appending one permutation to a refinement word is the recursive `affineCompMap` step.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L214-L225
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L214-L225

import Definitions.hex_7e.hex_95.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepCells
import Definitions.hex_dc.hex_4e.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointFaceRefinement
import Definitions.hex_9f.hex_c9.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepEndpoints
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open ExplicitAffineRelativeCollar
open EndpointFaceRefinement
open RefinedAffineMap
open EquivariantPrismVertexParameters
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.refinedChart_snoc_vertex
    (hp : Nat.Prime p) (N : Nat) (q : TopCell hp N)
    (pi : Equiv.Perm (Fin p)) (i : Fin p) :
    RefinedAffineMap.chart hp N q
        (prefixBarycenter (p - 1) (Simplex.refinementIndexPerm pi)
          (Fin.cast (Nat.sub_add_cancel hp.pos).symm i)) =
      RefinedAffineMap.vertex hp (N + 1) (q.1, Fin.snoc q.2 pi)
        (Fin.cast (Nat.sub_add_cancel hp.pos).symm i) := by sorry
