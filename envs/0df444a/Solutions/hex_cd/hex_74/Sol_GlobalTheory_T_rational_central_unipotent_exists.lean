-- Prove2me | solution 1 for GlobalTheory.T.rational_central_unipotent_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:50:21.699963+00:00
-- url     : https://prove2.me/submissions/6240337f-e8ea-41ee-b637-f6231e800961

import Mathlib
import Definitions.hex_64.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCentralUnipotentExists
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_6f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCentralUnipotentExistsStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ae.hex_ae.Thm_GlobalTheory_ThK_UnipDom_exists_ratCentral_coC_translate_plane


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.UnipDom
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁), IsCMExt F E σ → (∀ i j, σ (Y.J j i) = -Y.J i j) → IsIsoPlane σ B H Y Y₁ → ∀ q : F, ∃ γ ∈ unip σ Y H, γ ∈ ratU σ Y.J ∧ ∀ u ∈ unip σ Y H, coA σ Y.J H (γ * u) = coA σ Y.J H u ∧ coC σ Y.J H (γ * u) = algebraMap (AF F) (AE F E) (algebraMap F (AF F) q) + coC σ Y.J H u := by
  first | exact @GlobalTheory.ThK.UnipDom.exists_ratCentral_coC_translate_plane | exact GlobalTheory.ThK.UnipDom.exists_ratCentral_coC_translate_plane | (intros; apply GlobalTheory.ThK.UnipDom.exists_ratCentral_coC_translate_plane <;> assumption)
end _root_.GlobalTheory.T
