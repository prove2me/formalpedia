-- Prove2me | Theorems.hex_00.hex_85.Thm_GlobalTheory_BcUnique_dens_mul_pull
-- name    : GlobalTheory.BcUnique.dens_mul_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:27:27.842853+00:00
-- url     : https://prove2.me/theorems/00850515-cdea-537d-a4b0-fea6538bb019
-- title:
--   Bc Unique: dens mul pull
-- statement:
--   The Bc Unique construction uses the dens mul pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousFibreIntegralCutoff.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousFibreIntegralCutoff.lean#L17-L22

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_f8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibrePullbackFormLocalCoordinatesStatement
import Definitions.hex_79.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqEuclideanIntegralOfSupportInChart
import Definitions.hex_3d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormPullbackHolomorphic
import Definitions.hex_ce.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormMulStatement
import Definitions.hex_c1.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFibreIntegralCutoff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set MeasureTheory Filter
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real Topology
open GlobalTheory GlobalTheory.BcUnique

theorem GlobalTheory.BcUnique.dens_mul_pull {n m : ℕ} (L : V n →L[ℂ] V m) (c : ℂ) (a : Alt m) :
    dens (algebraMap ℂ (Alt n) c * pull L a) = c * ∑ S, (bas m).repr a S * dens (pull L (bas m S)) := by sorry
