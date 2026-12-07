-- Prove2me | solution 1 for GlobalTheory.T.unipotent_coord_additive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:23:18.553514+00:00
-- url     : https://prove2.me/submissions/7545566a-f5d4-4e7f-8005-d4c13ecf1d48

import Mathlib
import Definitions.hex_db.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordAdditive
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_98.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordAdditiveStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a2.hex_53.Thm_GlobalTheory_ThK_UnipDom_coA_mul_of_isIsoPlane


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁), IsCMExt F E σ → (∀ i j, σ (Y.J j i) = -Y.J i j) → IsIsoPlane σ B H Y Y₁ → ∀ u ∈ unip σ Y H, ∀ v ∈ unip σ Y H, coA σ Y.J H (u * v) = coA σ Y.J H u + coA σ Y.J H v := by
  first | exact @GlobalTheory.ThK.UnipDom.coA_mul_of_isIsoPlane | exact GlobalTheory.ThK.UnipDom.coA_mul_of_isIsoPlane | (intros; apply GlobalTheory.ThK.UnipDom.coA_mul_of_isIsoPlane <;> assumption)
end _root_.GlobalTheory.T
