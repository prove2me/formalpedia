-- Prove2me | Theorems.hex_3e.hex_d8.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierCore_maximal_raw_index_eq_of_vertex_eq
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.maximal_raw_index_eq_of_vertex_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:41.141602+00:00
-- url     : https://prove2.me/theorems/3ed8d511-393e-580b-9112-0cf9d8706057
-- title:
--   Refined Chart Carrier Core: maximal raw index eq of vertex eq
-- statement:
--   Shared vertices of two maximal flags occur at the same rank.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L51-L59
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L51-L59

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
open MaximalFlagCode
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.maximal_raw_index_eq_of_vertex_eq
    (hp : Nat.Prime p) (s t : Simplex p (p - 1))
    {i j : Fin (p - 1 + 1)} (h : s i = t j) :
    i = j := by sorry
