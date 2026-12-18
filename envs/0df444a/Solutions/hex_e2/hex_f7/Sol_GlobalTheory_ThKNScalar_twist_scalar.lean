-- Prove2me | solution 1 for GlobalTheory.ThKNScalar.twist_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T00:14:02.648012+00:00
-- url     : https://prove2.me/submissions/555e2307-6ec9-45a5-aace-729239d70e88

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModelsStatement
import Definitions.hex_98.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationTripleUnfoldingStatement
import Definitions.hex_8d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigFirstEvalCharCompatStatement
import Definitions.hex_c3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationTheta
import Theorems.hex_53.hex_f7.Thm_GlobalTheory_ThKNScalar_proj_adm
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_db.hex_69.Thm_GlobalTheory_T_config_first_eval_char_compat
import Theorems.hex_62.hex_e2.Thm_GlobalTheory_T_eigen_intertwiner_good_models
import Theorems.hex_7f.hex_8d.Thm_GlobalTheory_T_eval_comp_om_rho_equivariant_isoA_invariant
import Theorems.hex_55.hex_91.Thm_GlobalTheory_ThK_Check_isPair_of_isTriple
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThKNScalar
namespace GlobalTheory.ThKNScalar
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W), IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (k : UA σ G.V.J) (a : AE F E), mat k *ᵥ incV F H.x = a • incV F H.x →
    (∀ z : Fin b → AE F E, ∃ c : AE F E, mat k *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ z + c • incV F H.x) →
    ∃ c : ℂ, ∀ Ψ ∈ schA F (Fin (b + 2) × Fin (b + 2 + a')), e (om (k, 1) Ψ) = c • e Ψ := by
  intro hKP F E _ _ _ _ _ σ B b a' G G₁ H H' hC e he X om om' om₁ om₁' hT hT₁ k a hx hι
  have hP := (GlobalTheory.ThK.Check.isPair_of_isTriple hT).1
  have hP₁ := (GlobalTheory.ThK.Check.isPair_of_isTriple hT₁).1
  have hS := IsUWeilPair.isUSplitting hP.weil
  obtain ⟨h1, h2⟩ := GlobalTheory.T.eval_comp_om_rho_equivariant_isoA_invariant F E σ B b a' G G₁ H H' hC e he X om om' hT k a hx hι
  refine GlobalTheory.T.config_first_eval_char_compat hKP F E σ B b a' G G₁ H H' hC e he X om om' om₁ om₁' hT hT₁ (e ∘ₗ om (k, 1)) h1 h2 fun y => ?_
  have := hS.adm (k, 1) _ (GlobalTheory.T.eigen_intertwiner_good_models F E σ B _ _ _ _ G.V G.W G₁.V G₁.W G.M G₁.M H.ι H'.ι _ e hP.good hP₁.good he _
    (proj_adm F _ y))
  rwa [LinearMap.comp_assoc] at this
end GlobalTheory.ThKNScalar
