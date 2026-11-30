-- Prove2me | Theorems.hex_04.hex_e3.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_sumE_eq
-- name    : Formalism.L2.Th1.D.TranslateJetMomentLawAnyIdempotentLevel.sumE_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T10:35:31.832042+00:00
-- url     : https://prove2.me/theorems/04e3fc0f-6cb4-443a-a002-afe9fba58c90
-- title:
--   Translate Jet Moment Law Any Idempotent Level: sum E eq
-- statement:
--   The Translate Jet Moment Law Any Idempotent Level construction uses the sum E eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/FirstMomentIdempotentLaw.lean#L155-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/FirstMomentIdempotentLaw.lean#L155-L159

import Definitions.hex_ab.hex_3d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionPointsIntegral
import Definitions.hex_da.hex_2b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SubstFirstCoboundaryThree
import Definitions.hex_0f.hex_7a.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_IpNormPowSubPowLe
import Definitions.hex_56.hex_84.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_EqZeroOfPowEqOne
import Definitions.hex_86.hex_9b.Def_Formalism_FormalGroupWitt_WeightInvariance
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_1b.hex_07.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_FirstMomentIdempotentLaw
import Theorems.hex_b2.hex_d3.Thm_Formalism_InvariantFactorPaths_G7_frobVar_eq_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp torus)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq UnrOK IsLawOfLog frobVar frobVar_eq_expand)
open MvPowerSeries
open Formalism.L2.Th1.D.TranslateJetMomentLawAnyIdempotentLevel
open Pair KernelCokernelKilling
variable {K : Type} [Field K] {d : ℕ} [NeZero d]
variable {ι : Type}

theorem Formalism.L2.Th1.D.TranslateJetMomentLawAnyIdempotentLevel.sumE_eq {τ : Type} (σ : K →+* K) (om oms : ι → K) (r : ι) (L : ZMod d → MvPowerSeries τ K) :
    (∑ s : ZMod d, if s.val % 2 = 0 then C (σ^[s.val] (oms r)) * L s else 0) =
      ∑ s : ZMod d, C (pXY σ om oms (false, r) s) * L s := by sorry
