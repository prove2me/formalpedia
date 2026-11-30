-- Prove2me | Theorems.hex_3e.hex_15.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepEndpoints_subdivisionSign_snoc
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.subdivisionSign_snoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:15:39.954141+00:00
-- url     : https://prove2.me/theorems/3e15d780-788d-5753-8a1c-40f401ea5408
-- title:
--   Relative Subdivision One Step Endpoints: subdivision Sign snoc
-- statement:
--   The subdivision sign factors when one final permutation is appended.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L93-L98
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L93-L98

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.subdivisionSign_snoc
    (N : Nat) (rho : RefinementWord p N) (pi : Equiv.Perm (Fin p)) :
    subdivisionSign (N + 1) (Fin.snoc rho pi) =
      subdivisionSign N rho * ((Equiv.Perm.sign pi : Int) : ZMod p) := by sorry
