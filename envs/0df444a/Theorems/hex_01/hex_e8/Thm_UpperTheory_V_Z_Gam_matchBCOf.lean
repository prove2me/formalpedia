-- Prove2me | Theorems.hex_01.hex_e8.Thm_UpperTheory_V_Z_Gam_matchBCOf
-- name    : UpperTheory.V.Z.Gam.matchBCOf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T02:00:37.557187+00:00
-- url     : https://prove2.me/theorems/01e8de34-9042-516c-9cec-957351df8597
-- title:
--   Gam: match BCOf
-- statement:
--   The Gam construction uses the match BCOf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/GammaLaurentFactors/LocalEmbeddingNorms/MatchBCOf.lean#L189-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/GammaLaurentFactors/LocalEmbeddingNorms/MatchBCOf.lean#L189-L252

import Definitions.hex_3a.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LocalEmbeddingNorms_MatchIndOf
import Definitions.hex_47.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LocalEmbeddingNorms_MatchBCOf
import Theorems.hex_76.hex_b7.Thm_Formalism_EigenvalueLevelCeiling_exists_bad
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_6a.hex_ec.Thm_Formalism_FourierDecayAlt_P_S3x4_exists_over
import Theorems.hex_eb.hex_fd.Thm_Formalism_HC_Der_exists_over
import Theorems.hex_10.hex_94.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_cnt_congr
import Theorems.hex_54.hex_36.Thm_Formalism_HermitianLattices_Ext_L3_unitaryAbsoluteValueBounds_cnt_congr
import Theorems.hex_06.hex_fe.Thm_Formalism_L2_Host_HChar_unrAt_iff
import Theorems.hex_6c.hex_a2.Thm_Formalism_L2_SG_Pf_G1_exists_over
import Theorems.hex_83.hex_6a.Thm_Formalism_MainNotions_GL3Columns_ClsInt_cnt_zero
import Theorems.hex_36.hex_38.Thm_Formalism_MainNotions_PlaneGram_TwistData_cnt_zero
import Theorems.hex_bc.hex_9e.Thm_Formalism_RankGapBounds_LocalQuadraticParts_pick
import Theorems.hex_fa.hex_e3.Thm_Formalism_ThetaLiftIndependence_DefiniteClassRepresentatives_pick_spec
import Theorems.hex_9c.hex_e8.Thm_GlobalTheory_Biadditive_exists_over
import Theorems.hex_5e.hex_d7.Thm_GlobalTheory_CMVal_InhabK_exists_over
import Theorems.hex_30.hex_dd.Thm_GlobalTheory_CharVal_exists_over
import Theorems.hex_f2.hex_f8.Thm_GlobalTheory_HeckeSplit_unrAt_iff
import Theorems.hex_ac.hex_03.Thm_GlobalTheory_HilbertRecip_exists_over
import Theorems.hex_01.hex_03.Thm_GlobalTheory_InfAdeleCM_exists_over
import Theorems.hex_cd.hex_df.Thm_GlobalTheory_LFun_IsEta_unrAt_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7b.hex_1b.Thm_GlobalTheory_Mem_Chr_CharModel_exists_over
import Theorems.hex_58.hex_9e.Thm_GlobalTheory_Mem_Chr_HChar_unrAt_iff
import Theorems.hex_03.hex_a1.Thm_GlobalTheory_Mem_RayData_cnt_zero
import Theorems.hex_22.hex_85.Thm_GlobalTheory_Mem_Top_Inh_exists_over
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_Mem_Top_TwFin_exists_over
import Theorems.hex_f7.hex_97.Thm_GlobalTheory_SelObstruction_finite_above
import Theorems.hex_1f.hex_fe.Thm_GlobalTheory_SplitReps_exists_bad
import Theorems.hex_67.hex_b1.Thm_GlobalTheory_UU_BiTransport_exists_over
import Theorems.hex_8c.hex_a4.Thm_GlobalTheory_ZH_MinorModel_exists_over
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_36.hex_3e.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_exists_over_433e35f3a722

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Polynomial Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.HenQ UpperTheory.V.Z.Bc UpperTheory.V.Published
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL UpperTheory.Zero.LLC UpperTheory.V.Z.Inf
open GroundTheory.Global.SemiLocal
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Gam
open BaseChangeTwists

theorem UpperTheory.V.Z.Gam.matchBCOf : MatchBCOf := by sorry
