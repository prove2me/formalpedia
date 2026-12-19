-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.Fo.lamEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T04:18:10.178452+00:00
-- url     : https://prove2.me/submissions/46c7d770-4e6d-4cf4-a40e-e98cfdff2437

import Definitions.hex_fc.hex_74.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_XApply
import Definitions.hex_aa.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_LiftLin
import Definitions.hex_19.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_Smooth
import Definitions.hex_27.hex_7f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_LamEx
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_e3.hex_7a.Thm_Formalism_L2_SG_Pf_RedBasicsPf_coe_smul
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_d6.hex_2d.Thm_GlobalTheory_FinWeilO_coe_smul
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_fa.hex_fc.Thm_GlobalTheory_GLq_LabelModel_lift
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_6d.hex_1c.Thm_GlobalTheory_SelObstruction_IsConn_lift
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_20.hex_17.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_coe_smul
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_fd.hex_53.Thm_UpperTheory_ConvolutionTheory_R2_Fo_liftLin
import Theorems.hex_47.hex_85.Thm_UpperTheory_ConvolutionTheory_R2_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Fo
open scoped Classical
namespace UpperTheory.ConvolutionTheory.R2.Fo
theorem _root_.solution :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] (D : Dat F E) (W : Weil D) (M : Meas F) (π : TR.CuspSub F 2), ∃ Λ : TR.Sm F 2 →ₗ[ℂ] S4 F →ₗ[ℂ] Sm E 2, ∀ f ∈ π.V, ∀ φ ∈ Fock D.δ, (Λ f φ).1 = lift W M f.1 φ := by
  intro F E _ _ _ _ _ _ _ D W M π
  have hs := UpperTheory.ConvolutionTheory.R2.smooth F E D W M π
  have hl := UpperTheory.ConvolutionTheory.R2.Fo.liftLin F E D W M π
  let G : π.V → Fock D.δ → Sm E 2 := fun f φ => (hs f.1 f.2 φ.1 φ.2).choose
  have hG : ∀ f φ, (G f φ).1 = lift W M f.1.1 φ.1 := fun f φ => (hs f.1 f.2 φ.1 φ.2).choose_spec
  let L : π.V →ₗ[ℂ] Fock D.δ →ₗ[ℂ] Sm E 2 := LinearMap.mk₂ ℂ G
    (fun f f' φ => Subtype.ext (by
      have h := (hl f.1 f.2 φ.1 φ.2).1 f'.1 f'.2
      rw [Submodule.coe_add, hG, hG, hG]
      exact h))
    (fun c f φ => Subtype.ext (by
      have h := ((hl f.1 f.2 φ.1 φ.2).2.2 c).1
      rw [Submodule.coe_smul, hG, hG]
      exact h))
    (fun f φ φ' => Subtype.ext (by
      have h := (hl f.1 f.2 φ.1 φ.2).2.1 φ'.1 φ'.2
      rw [Submodule.coe_add, hG, hG, hG]
      exact h))
    (fun c f φ => Subtype.ext (by
      have h := ((hl f.1 f.2 φ.1 φ.2).2.2 c).2
      rw [Submodule.coe_smul, hG, hG]
      exact h))
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective π.V.subtype (Submodule.ker_subtype _)
  obtain ⟨s, hs'⟩ := LinearMap.exists_leftInverse_of_injective (Fock D.δ).subtype (Submodule.ker_subtype _)
  refine ⟨L.compl₁₂ r s, fun f hf φ hφ => ?_⟩
  have e1 : r f = ⟨f, hf⟩ := LinearMap.congr_fun hr ⟨f, hf⟩
  have e2 : s φ = ⟨φ, hφ⟩ := LinearMap.congr_fun hs' ⟨φ, hφ⟩
  rw [LinearMap.compl₁₂_apply, e1, e2]
  exact hG _ _
end UpperTheory.ConvolutionTheory.R2.Fo
