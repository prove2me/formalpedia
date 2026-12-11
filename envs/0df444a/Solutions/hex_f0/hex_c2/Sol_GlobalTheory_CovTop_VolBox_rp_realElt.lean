-- Prove2me | solution 1 for GlobalTheory.CovTop.VolBox.rp_realElt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T20:58:48.231286+00:00
-- url     : https://prove2.me/submissions/77e0edc7-a3d4-4e8c-9b34-a464999156aa

import Mathlib
import Definitions.hex_cd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermMMulTranspose
import Definitions.hex_6a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelMeasurePushforwardEqProductRealMeasures
import Definitions.hex_71.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureTranslateLevelRealBoxLeIndexMul
import Theorems.hex_8c.hex_c5.Thm_CrisRestriction_Bridge_CrisIncl_CrisRestrictionLemmas_exists_factor
import Theorems.hex_20.hex_4c.Thm_Formalism_FourierDecayAlt_P_A6x2_exists_factor
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_58.hex_37.Thm_Formalism_FourierDecayAlt_P_S3x4_exists_factor
import Theorems.hex_82.hex_77.Thm_Formalism_IndefR_Links_exists_factor
import Theorems.hex_05.hex_76.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_SZ_rp
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d5.hex_47.Thm_GlobalTheory_CompIdem_exists_factor
import Theorems.hex_c3.hex_aa.Thm_GlobalTheory_DetExtend_exists_factor
import Theorems.hex_91.hex_07.Thm_GlobalTheory_DetSpread_exists_factor
import Theorems.hex_4e.hex_41.Thm_GlobalTheory_Dict_VacNorm_exists_factor
import Theorems.hex_85.hex_42.Thm_GlobalTheory_DivisibleHom_exists_factor
import Theorems.hex_a8.hex_cb.Thm_GlobalTheory_EndDivisible_exists_factor
import Theorems.hex_89.hex_fc.Thm_GlobalTheory_ExtensionRigidity_exists_factor
import Theorems.hex_7e.hex_5d.Thm_GlobalTheory_FieldModel_exists_factor
import Theorems.hex_86.hex_6a.Thm_GlobalTheory_FormalChart_exists_factor
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_31.hex_c8.Thm_GlobalTheory_GtDescent_exists_factor
import Theorems.hex_85.hex_37.Thm_GlobalTheory_JacGen_exists_factor
import Theorems.hex_31.hex_86.Thm_GlobalTheory_LatticeDatum_exists_factor
import Theorems.hex_30.hex_99.Thm_GlobalTheory_Mem_SignatureFactor_exists_factor
import Theorems.hex_b1.hex_8e.Thm_GlobalTheory_ModelDescent_exists_factor
import Theorems.hex_fc.hex_33.Thm_GlobalTheory_NormGen_exists_factor
import Theorems.hex_63.hex_fb.Thm_GlobalTheory_PolSpread_exists_factor
import Theorems.hex_67.hex_88.Thm_GlobalTheory_PowTorusProj_exists_factor
import Theorems.hex_c2.hex_d3.Thm_GlobalTheory_PowTorus_exists_factor
import Theorems.hex_0d.hex_18.Thm_GlobalTheory_PowerPullback_exists_factor
import Theorems.hex_45.hex_66.Thm_GlobalTheory_RealBoxMeasure_infMat_realElt
import Theorems.hex_bd.hex_6a.Thm_GlobalTheory_RealBoxMeasure_mat_cancel
import Theorems.hex_c3.hex_f5.Thm_GlobalTheory_RealBoxMeasure_realMat_mem
import Theorems.hex_cc.hex_90.Thm_GlobalTheory_RealBoxMeasure_realMat_of
import Theorems.hex_90.hex_91.Thm_GlobalTheory_RestrMeas_IsRestrGroup_exists_factor
import Theorems.hex_8a.hex_54.Thm_GlobalTheory_TorusQuotientLift_exists_factor
import Theorems.hex_b2.hex_f0.Thm_GlobalTheory_UU_FormalTorusPts_exists_factor
import Theorems.hex_a9.hex_08.Thm_GlobalTheory_ZH_ToImm_exists_factor
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_c9.hex_65.Thm_GlobalTheory_ZM_GenericTrdeg_exists_factor
import Theorems.hex_d8.hex_39.Thm_GlobalTheory_ZM_RepMap_exists_factor
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CovTop.VolUp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.VolBox
variable {D : D7}
namespace GlobalTheory.CovTop.VolBox
theorem _root_.solution (V : HSp D) (θ : InfFam D) (A : Frames V) (rp : GA D V →* (∀ ρ, Upq V ρ)) (hV : V.SigOK)
    (hθ : IsInfFam θ) (hA : IsFrames V A) (hrp : IsRealPart V θ A rp) (b : ∀ ρ, Upq V ρ) :
    rp (realElt θ V fun ρ => realMat V A ρ (b ρ)) = b := by
  funext ρ
  refine GlobalTheory.RealBoxMeasure.mat_cancel V hV A hA ρ ?_
  obtain ⟨C, h1, -⟩ := (GlobalTheory.Mem.SignatureFactor.exists_factor _ _ _ _ (hV (tauE D ρ))).2.2 (A ρ) (hA ρ)
  have e : UpqT.mat (b ρ) * A ρ = A ρ * (C * (UpqT.mat (b ρ) * A ρ)) := by
    rw [← Matrix.mul_assoc (A ρ), h1, Matrix.one_mul]
  rw [hrp, GlobalTheory.RealBoxMeasure.infMat_realElt θ hθ V _ (fun τ => GlobalTheory.RealBoxMeasure.realMat_mem V hV A hA τ _) ρ,
    GlobalTheory.RealBoxMeasure.realMat_of V A hA ρ _ _ e, ← e]
end GlobalTheory.CovTop.VolBox
