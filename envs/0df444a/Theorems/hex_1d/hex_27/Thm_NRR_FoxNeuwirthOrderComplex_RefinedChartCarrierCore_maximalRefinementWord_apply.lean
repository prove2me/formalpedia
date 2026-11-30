-- Prove2me | Theorems.hex_1d.hex_27.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierCore_maximalRefinementWord_apply
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.maximalRefinementWord_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:10:12.37114+00:00
-- url     : https://prove2.me/theorems/1d277eb8-a4fb-5a08-b3a0-c7dba69501a5
-- title:
--   Refined Chart Carrier Core: maximal Refinement Word apply
-- statement:
--   The Refined Chart Carrier Core construction uses the maximal Refinement Word apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L150-L152
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L150-L152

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

theorem NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.maximalRefinementWord_apply
    (N : Nat) (rho : RefinementWord p N) (k : Fin N) :
    maximalRefinementWord N rho k = Simplex.refinementIndexPerm (p := p) (rho k) := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.maximalRefinementWord_apply
