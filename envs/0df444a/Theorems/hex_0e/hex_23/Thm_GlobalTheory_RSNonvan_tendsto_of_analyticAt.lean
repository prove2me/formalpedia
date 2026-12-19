-- Prove2me | Theorems.hex_0e.hex_23.Thm_GlobalTheory_RSNonvan_tendsto_of_analyticAt
-- name    : GlobalTheory.RSNonvan.tendsto_of_analyticAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:40:56.884417+00:00
-- url     : https://prove2.me/theorems/0e23f916-f113-52d3-8c96-3477210dc5b3
-- title:
--   RSNonvan: tendsto of analytic At
-- statement:
--   The RSNonvan construction uses the tendsto of analytic At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankinSelbergPartialLTendstoNeZeroAtOne.lean#L110-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankinSelbergPartialLTendstoNeZeroAtOne.lean#L110-L115

import Mathlib
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGoodEmptyIff
import Definitions.hex_01.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalRankinSelbergLogarithmFormulaStatement
import Definitions.hex_dd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenDirichletHasSumIteratedDeriv
import Definitions.hex_60.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOneLeNormPsumMultiset
import Definitions.hex_ac.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergGLnGLmPartialLEqDivEntireStatement
import Definitions.hex_98.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergSameDegreeMeromorphicContinuationStatement
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormProdSatakeParametersUnitaryEqOneStatement
import Definitions.hex_ce.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterNormSqLtAbsNormUnitaryCuspStatement
import Definitions.hex_2d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodRankinSelbergPlaceSetSupersetTotallyCoStatement
import Definitions.hex_e2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalRankinSelbergFactorConjTendstoOneNeZeroStatement
import Definitions.hex_dc.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DirichletSeriesExponentialSumConvergesStatement
import Definitions.hex_ca.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PartialRankinSelbergProductConjSwapRealStatement
import Definitions.hex_ea.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLTendstoNeZeroAtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW Filter Topology Formalism.UG GlobalTheory.RSNonvan
open GlobalTheory GlobalTheory.RSNonvan
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.RSNonvan.tendsto_of_analyticAt {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 1) :
    Tendsto (fun x : ℝ => G x) (𝓝[>] 1) (𝓝 (G 1)) := by sorry
