-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.eisensteinLowWeight.absD_mul_infGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T18:16:57.353416+00:00
-- url     : https://prove2.me/submissions/b08a5ca7-abc3-4c70-ae00-8d6b21ee4d2b

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_44.hex_16.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_CentralCharacterHolds
import Definitions.hex_49.hex_9f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LibFresh
import Definitions.hex_37.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ChartEisIntDifferentiableAt
import Definitions.hex_b6.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_EisensteinLowWeight
import Theorems.hex_b1.hex_27.Thm_UpperTheory_HilbertEisensteinWeightOne_eisensteinLowWeight_ideleModule_infId
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_cc.hex_2b.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_mul
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_c7.hex_f3.Thm_Formalism_MainNotions_PairMembershipBlocks_val_mul
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_f3.hex_ee.Thm_GlobalTheory_CuspRep_det_infGL
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_02.hex_f7.Thm_PI_QuotSetU_UnitaryGroupMassFormula_ModW_MG_val_mul
import Theorems.hex_da.hex_bd.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_ideleModule_infId
import Theorems.hex_7b.hex_6c.Thm_UpperTheory_V_TR_det_infGL
import Theorems.hex_e4.hex_f1.Thm_WlocSk_HM_Grp_val_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.eisensteinLowWeight
open Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace UpperTheory.HilbertEisensteinWeightOne.eisensteinLowWeight
theorem _root_.solution (g : GA F 2) (y : GL (Fin 2) (UpperTheory.V.TR.Rinf F)) :
    absD (g * UpperTheory.V.TR.infGL F 2 y) = absD g * ∏ w, |(Matrix.GeneralLinearGroup.det y).val w| := by
  unfold absD
  rw [map_mul, UpperTheory.V.TR.det_infGL, map_mul, Positive.val_mul, ideleModule_infId]
end UpperTheory.HilbertEisensteinWeightOne.eisensteinLowWeight
