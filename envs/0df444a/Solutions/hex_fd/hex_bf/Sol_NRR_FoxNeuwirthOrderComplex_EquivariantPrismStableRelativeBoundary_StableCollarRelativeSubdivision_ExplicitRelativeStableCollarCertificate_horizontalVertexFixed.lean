-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivision.ExplicitRelativeStableCollarCertificate.horizontalVertexFixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:26:38.686642+00:00
-- url     : https://prove2.me/submissions/654b3649-1aba-45df-a805-ebadebe5b3be

import Definitions.hex_7f.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarExistenceAudit
import Definitions.hex_08.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarGenericity
import Definitions.hex_d9.hex_ce.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpoints
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_c9.hex_fc.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivision
import Theorems.hex_59.hex_f4.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_horizontalVertexFixed_replaceMovable_endpointAdjustedAssignment


set_option autoImplicit true
open NRR
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open FoxNeuwirthOrderComplex
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivision
open EquivariantCoordinateHomotopy
open RefinedAffineMap
variable {p : Nat}
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivision.ExplicitRelativeStableCollarCertificate
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivision.ExplicitRelativeStableCollarCertificate
theorem _root_.solution
    {hp : Nat.Prime p}
    {F₀ F₁ : ZeroFreeMap hp}
    {H : ZeroFreeHomotopy hp F₀ F₁}
    {A₀ : StableRegularApproximation hp F₀.map}
    {A₁ : StableRegularApproximation hp F₁.map}
    (C : ExplicitRelativeStableCollarCertificate hp H A₀ A₁) :
    HorizontalVertexFixed hp A₀ A₁ C.collar C.assignment := by
  exact horizontalVertexFixed_replaceMovable_endpointAdjustedAssignment hp H A₀ A₁
    C.collar C.movableAssignment
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivision.ExplicitRelativeStableCollarCertificate
