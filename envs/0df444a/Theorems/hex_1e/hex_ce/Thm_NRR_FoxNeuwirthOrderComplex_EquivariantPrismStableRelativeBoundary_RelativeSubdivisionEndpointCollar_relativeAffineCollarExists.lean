-- Prove2me | Theorems.hex_1e.hex_ce.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionEndpointCollar_relativeAffineCollarExists
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionEndpointCollar.relativeAffineCollarExists
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:45:56.616833+00:00
-- url     : https://prove2.me/theorems/1ece85bb-b887-5962-b38a-c59980c989c4
-- title:
--   Relative Subdivision Endpoint Collar: relative Affine Collar Exists
-- statement:
--   Existence of a genuine endpoint-identified relative affine collar for arbitrary levels.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionEndpointCollar.lean#L91-L96
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionEndpointCollar.lean#L91-L96

import Definitions.hex_31.hex_c1.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarCompose
import Definitions.hex_91.hex_63.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarThinSlabsEndpoints
import Definitions.hex_03.hex_a9.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionEndpointCollar
set_option autoImplicit true
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionEndpointCollar
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarReverse
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionEndpointCollar.relativeAffineCollarExists
    (hp : Nat.Prime p) (N₀ N₁ : Nat) :
    ∃ (M L : Nat), RelativeAffineCollarExists hp N₀ N₁ M L := by sorry
