-- Prove2me | solution 2 for GlobalTheory.ThK.UnipDom.RatCentral.gam_map_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:06:49.989706+00:00
-- url     : https://prove2.me/submissions/717da34f-f294-49ee-94a0-07188727a284

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_61.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCentralUnipotentTranslate
import Theorems.hex_4a.hex_05.Thm_GlobalTheory_ThK_UnipDom_RatCentral_cA_inclR
import Theorems.hex_a6.hex_bd.Thm_GlobalTheory_ThK_UnipDom_RatCentral_gam_unitary
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.RatCentral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThK.UnipDom.RatCentral
theorem _root_.solution {σ : E →ₐ[F] E} (hσ : ∀ x, σ (σ x) = x) {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : ∀ i j, σ (J j i) = -J i j) {x : Fin n → E} (hxx : form σ J x x = 0) (q : F) :
    Matrix.GeneralLinearGroup.map (inclR (F := F) (E := E) (AF F)) (gamGL σ J x hxx (algebraMap F E q)) ∈
      UG (cA σ) (incM F J) := by
  show ((gam σ J x (algebraMap F E q)).map (inclR (F := F) (AF F)))ᵀ * incM F J *
      ((gam σ J x (algebraMap F E q)).map (inclR (F := F) (AF F))).map (cA σ) = incM F J
  have hc : (cA σ) ∘ (inclR (F := F) (E := E) (AF F)) = (inclR (F := F) (AF F)) ∘ σ := funext (cA_inclR σ)
  rw [Matrix.map_map, hc, ← Matrix.map_map, ← Matrix.transpose_map, incM, ← Matrix.map_mul, ← Matrix.map_mul,
    gam_unitary hσ hJ hxx q]
end GlobalTheory.ThK.UnipDom.RatCentral
