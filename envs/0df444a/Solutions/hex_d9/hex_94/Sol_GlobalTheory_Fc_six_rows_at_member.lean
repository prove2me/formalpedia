-- Prove2me | solution 1 for GlobalTheory.Fc.six_rows_at_member
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T08:51:50.404495+00:00
-- url     : https://prove2.me/submissions/5aae5124-bae5-4615-9c7b-b66164fc5324

import Mathlib
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaChr
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AllRows
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_6a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodTwistCoresOverTrueColumnsStatement
import Definitions.hex_21.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeColumnValuationsBundlePointsOverColumnStatement
import Definitions.hex_f0.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ReferencePeriodIntegralBundlePointsOfOverColumnsStatement
import Definitions.hex_3b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedPeriodsIntegralAtBundlePointsStatement
import Definitions.hex_e5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ReferenceChainEvaluationBundlePointsOverColumnsAStatement
import Definitions.hex_ef.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedChainEvaluationRationalIntegralBundlePoinStatement
import Definitions.hex_86.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RealSideColumnsCompatibleBundlePointsOverColumnsStatement
import Definitions.hex_80.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodEntriesAtBuilt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_ec.hex_0b.Thm_GlobalTheory_Fc_largeBaseProperty_true
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_50.hex_b0.Thm_GlobalTheory_T_goodTwistCores_over_trueColumns
import Theorems.hex_46.hex_04.Thm_GlobalTheory_T_levelPrimeColumnValuations_bundlePoints_overColumns
import Theorems.hex_41.hex_4a.Thm_GlobalTheory_T_realSideColumnsCompatible_bundlePoints_overColumns
import Theorems.hex_3a.hex_37.Thm_GlobalTheory_T_referenceChainEvaluationAtBundlePoints_of_overCols
import Theorems.hex_c4.hex_65.Thm_GlobalTheory_T_referencePeriodIntegral_bundlePoints_of_overColumns
import Theorems.hex_37.hex_32.Thm_GlobalTheory_T_twistedChainEvaluation_rational_integral_bundlePoints
import Theorems.hex_3c.hex_9f.Thm_GlobalTheory_T_twistedPeriods_integral_at_bundlePoints


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Fc.Cv NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fc
namespace GlobalTheory.Fc
theorem _root_.solution : ∀ (𝒮 : Slots) (Lk : LkT Bundle),
    (Lg1 KPx (IsBuiltE 𝒮) (IsGoodE 𝒮) fun S => PeriodEntriesOverColumns.ReferenceChainEvaluationAtBundlePoints S Lk) ∧
    (Lg1 KPx (IsBuiltE 𝒮) (IsGoodE 𝒮) fun S => PeriodEntriesOverColumns.TwistedPointAtBundlePoints S Lk) ∧
    (Lg1 KPx (IsBuiltE 𝒮) (IsGoodE 𝒮) fun S => PeriodEntriesOverColumns.PeriodAtZeroAtBundlePoints S Lk) ∧
    (Lg1 KPx (IsBuiltE 𝒮) (IsGoodE 𝒮) fun S => PeriodEntriesOverColumns.TwistedPeriodAtBundlePoints S Lk) ∧
    (Lg1 KPx (IsBuiltE 𝒮) (IsGoodE 𝒮) fun S => PeriodEntriesOverColumns.Row_tie S Lk) ∧
    (Lg1 KPx (IsBuiltE 𝒮) (IsGoodE 𝒮) fun S => AllBundlePointProperties.LevelPrimeColumnValuationsAtBundlePoints S Lk) := by
  intro 𝒮 Lk
  have hC : OverCols (sAnd (IsGoodE 𝒮) fun _ _ _ _ _ => True) :=
    (GlobalTheory.T.goodTwistCores_over_trueColumns 𝒮 (fun _ _ _ _ _ => True)).2
  have hT : LargeBaseCondition KPx (IsBuiltE 𝒮) fun _ _ _ _ _ => True := largeBaseProperty_true
  exact ⟨⟨_, hT, GlobalTheory.T.referenceChainEvaluationAtBundlePoints_of_overCols _ hC _ Lk⟩, ⟨_, hT, GlobalTheory.T.twistedChainEvaluation_rational_integral_bundlePoints _ hC _ Lk⟩,
    ⟨_, hT, GlobalTheory.T.referencePeriodIntegral_bundlePoints_of_overColumns _ hC _ Lk⟩, ⟨_, hT, GlobalTheory.T.twistedPeriods_integral_at_bundlePoints _ hC _ Lk⟩,
    ⟨_, hT, GlobalTheory.T.realSideColumnsCompatible_bundlePoints_overColumns _ hC _ Lk⟩, ⟨_, hT, GlobalTheory.T.levelPrimeColumnValuations_bundlePoints_overColumns _ hC _ Lk⟩⟩
end GlobalTheory.Fc
