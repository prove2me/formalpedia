-- Prove2me | Theorems.hex_17.hex_42.Thm_GlobalTheory_FibTheta_extTrace_eq_lineCurv_sub
-- name    : GlobalTheory.FibTheta.extTrace_eq_lineCurv_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:11:52.506466+00:00
-- url     : https://prove2.me/theorems/17421b56-e639-516f-9b0e-c2984edfeafa
-- title:
--   Fib Theta: ext Trace eq line Curv sub
-- statement:
--   The Fib Theta construction uses the ext Trace eq line Curv sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/C1FDetMetricEqChernOne.lean#L110-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/C1FDetMetricEqChernOne.lean#L110-L119

import Mathlib
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaF
import Definitions.hex_69.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientCurvatureStatement
import Definitions.hex_b1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernFormPullback
import Definitions.hex_39.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtOneEq
import Definitions.hex_ba.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernIsometricEq
import Definitions.hex_44.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOmegaFormReal
import Definitions.hex_82.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricIsometricOfIsometry
import Definitions.hex_e2.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondChernDegreeFubiniStudyLine
import Definitions.hex_cf.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FsOne
import Definitions.hex_e6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_C1FDetMetricEqChernOne
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.FibLine
open GlobalTheory.GoodMetric (coordVec chernPoly curvPoly)
open scoped ContDiff ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.FibTheta
variable {n m : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {r : Type} [Fintype r] [DecidableEq r]

theorem GlobalTheory.FibTheta.extTrace_eq_lineCurv_sub {U : Set E} {K : E → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ} {z : E}
    (h : IsPosFrame U K) (hz : z ∈ U) (ξ η : E) :
    extTrace K z ξ η = lineCurv K z (Pi.single (.inl 0) 1) ξ η - chernOne (fun w => subGram (K w)) z ξ η := by sorry
