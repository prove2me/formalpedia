-- Prove2me | Theorems.hex_12.hex_76.Thm_GlobalTheory_MomN_contDiff_of_analytic
-- name    : GlobalTheory.MomN.contDiff_of_analytic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T04:23:42.849365+00:00
-- url     : https://prove2.me/theorems/1276f25e-41c8-512f-ae5b-0149ee4df07b
-- title:
--   Mom N: cont Diff of analytic
-- statement:
--   The Mom N construction uses the cont Diff of analytic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CmThetaBaseVectorTranslatesIntegral.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CmThetaBaseVectorTranslatesIntegral.lean#L20-L22

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_08.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsStandardIsometryFourthPowerSplitPrimeStatement
import Definitions.hex_70.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeJetsAreBoundedMomentsProdAndSumStatement
import Definitions.hex_2d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeJetsAreBoundedMomentsPullbackStatement
import Definitions.hex_40.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeJetsAreBoundedMomentsOfTensorFourthPowerStatement
import Definitions.hex_db.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmThetaTranslatesPrimeToQIntegralStatement
import Definitions.hex_df.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmThetaBaseVectorTranslatesIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
open GlobalTheory GlobalTheory.MomN

theorem GlobalTheory.MomN.contDiff_of_analytic {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : V → ℂ}
    (h : AnalyticOnNhd ℂ f Set.univ) : ContDiff ℂ ⊤ f := by sorry
