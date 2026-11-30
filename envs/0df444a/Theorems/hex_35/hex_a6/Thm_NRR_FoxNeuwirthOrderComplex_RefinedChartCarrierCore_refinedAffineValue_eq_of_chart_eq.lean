-- Prove2me | Theorems.hex_35.hex_a6.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierCore_refinedAffineValue_eq_of_chart_eq
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.refinedAffineValue_eq_of_chart_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:27:01.024761+00:00
-- url     : https://prove2.me/theorems/35a6bebe-a7a5-5d64-a527-64e0b4bec2c8
-- title:
--   Refined Chart Carrier Core: refined Affine Value eq of chart eq
-- statement:
--   The refined affine interpolation of one global sampling map is independent of the refined
--   chart representing the point.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L295-L332
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L295-L332

import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
import Definitions.hex_17.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionCharts
import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_c8.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeOrbitCycle
import Definitions.hex_44.hex_21.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierCore
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.refinedAffineValue_eq_of_chart_eq
    (hp : Nat.Prime p) (N : Nat)
    (F : ContinuousCoordinateMap p)
    (q r : TopCell hp N)
    (w v : StandardSimplex (p - 1))
    (h : chart hp N q (StandardSimplex.toDelta w) =
      chart hp N r (StandardSimplex.toDelta v)) :
    value hp N F q w = value hp N F r v := by sorry
