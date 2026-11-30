-- Prove2me | Theorems.hex_35.hex_83.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismSubdivisionMargin_exists_staircase_refinement_oscillation
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin.exists_staircase_refinement_oscillation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:01.658557+00:00
-- url     : https://prove2.me/theorems/35832e92-0db1-5966-89f0-b57cc3c59a8e
-- title:
--   Equivariant Prism Subdivision Margin: exists staircase refinement oscillation
-- statement:
--   At every fixed spatial subdivision level, sufficiently deep staircase subdivision makes the
--   homotopy oscillation on every refined prism simplex smaller than any prescribed positive bound.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismSubdivisionMargin.lean#L122-L182
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismSubdivisionMargin.lean#L122-L182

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin.exists_staircase_refinement_oscillation
    (hp : Nat.Prime p) (N : Nat)
    {F₀ F₁ : ZeroFreeMap hp} (H : ZeroFreeHomotopy hp F₀ F₁)
    {eps : Real} (heps : 0 < eps) :
    ∃ L : Nat, ∀ (q : PrismCell hp N L)
      (u v : StandardSimplex p),
      dist
        (H.map (chart hp N L q (StandardSimplex.toDelta u)))
        (H.map (chart hp N L q (StandardSimplex.toDelta v))) < eps := by sorry
