-- Prove2me | Theorems.hex_27.hex_e2.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismSubdivisionMargin_chart_eq_basePrismChart_affineCompMap
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin.chart_eq_basePrismChart_affineCompMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:59.216531+00:00
-- url     : https://prove2.me/theorems/27e2f60c-7113-5e30-9818-5b645066ce22
-- title:
--   Equivariant Prism Subdivision Margin: chart eq base Prism Chart affine Comp Map
-- statement:
--   A fully refined prism chart factors through its unrefined staircase chart and the iterated
--   barycentric subdivision map.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismSubdivisionMargin.lean#L81-L84
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismSubdivisionMargin.lean#L81-L84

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin.chart_eq_basePrismChart_affineCompMap
    (hp : Nat.Prime p) (N L : Nat) (q : PrismCell hp N L) (w : Delta p) :
    chart hp N L q w =
      basePrismChart hp N q.1 (affineCompMap p L q.2 w) := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin.chart_eq_basePrismChart_affineCompMap
