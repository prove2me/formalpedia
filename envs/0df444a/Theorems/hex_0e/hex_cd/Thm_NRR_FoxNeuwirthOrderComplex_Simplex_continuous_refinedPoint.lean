-- Prove2me | Theorems.hex_0e.hex_cd.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_continuous_refinedPoint
-- name    : NRR.FoxNeuwirthOrderComplex.Simplex.continuous_refinedPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:33:59.778322+00:00
-- url     : https://prove2.me/theorems/0ecd6454-96cb-5f07-bd71-6a46e4e1cf03
-- title:
--   Simplex: continuous refined Point
-- statement:
--   The refined chart is continuous in barycentric coordinates.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/SubdivisionCharts.lean#L207-L210
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/SubdivisionCharts.lean#L207-L210

import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_ad.hex_20.Def_NRR_PrimePolyhedron_FiniteCells
import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_17.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionCharts
set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
variable {p d : Nat}
open NRR.FoxNeuwirthOrderComplex.Simplex
variable (s : Simplex p (p - 1))

theorem NRR.FoxNeuwirthOrderComplex.Simplex.continuous_refinedPoint (N : Nat) (rho : RefinementWord p N) :
    Continuous (s.refinedPoint N rho) := by sorry
