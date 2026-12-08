-- Prove2me | Theorems.hex_26.hex_15.Thm_GlobalTheory_ThK_ConeInfDerivMeas_continuous_iteratedFDeriv_apply
-- name    : GlobalTheory.ThK.ConeInfDerivMeas.continuous_iteratedFDeriv_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T22:19:32.325907+00:00
-- url     : https://prove2.me/theorems/261587ba-45a1-5498-92ec-2c217606a4a2
-- title:
--   Cone Inf Deriv Meas: continuous iterated FDeriv apply
-- statement:
--   The Cone Inf Deriv Meas construction uses the continuous iterated FDeriv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAGoodModelEvaluationSecond.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAGoodModelEvaluationSecond.lean#L20-L30

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_02.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaIntegralUnfold
import Definitions.hex_77.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeAArchimedeanEvaluation
import Definitions.hex_57.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAGoodModelEvaluationSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeInfDerivMeas

theorem GlobalTheory.ThK.ConeInfDerivMeas.continuous_iteratedFDeriv_apply {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (n : ℕ)
    (y : κ → mixedEmbedding.mixedSpace F) : Continuous fun f : SInf F κ => iteratedFDeriv ℝ n (⇑f) y := by sorry
