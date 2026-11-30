-- Prove2me | Theorems.hex_47.hex_d7.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismSubdivisionMargin_exists_positive_homotopy_norm_margin
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin.exists_positive_homotopy_norm_margin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:59.217639+00:00
-- url     : https://prove2.me/theorems/47d7e32c-8d32-5cf3-a613-a2b2ee646bb9
-- title:
--   Equivariant Prism Subdivision Margin: exists positive homotopy norm margin
-- statement:
--   A zero-free homotopy has a uniform positive norm margin on the compact realization cylinder.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismSubdivisionMargin.lean#L87-L103
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismSubdivisionMargin.lean#L87-L103

import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
import Mathlib.Topology.UniformSpace.HeineCantor
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open SubdivisionPrismCharts
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin.exists_positive_homotopy_norm_margin
    (hp : Nat.Prime p)
    {F₀ F₁ : ZeroFreeMap hp} (H : ZeroFreeHomotopy hp F₀ F₁) :
    ∃ M : Real, 0 < M ∧
      ∀ z : Realization p × Set.Icc (0 : Real) 1, M ≤ ‖H.map z‖ := by sorry
