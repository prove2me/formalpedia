-- Prove2me | solution 1 for GlobalTheory.T.unipotent_coord_imaginary_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:19:07.149882+00:00
-- url     : https://prove2.me/submissions/fe90ad94-f23e-4465-bdf7-b87807689b16

import Mathlib
import Definitions.hex_3e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordImaginaryPart
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_94.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordImaginaryPartStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_9f.Thm_GlobalTheory_ThK_UnipDom_coC_sub_conj_plane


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁), IsCMExt F E σ → (∀ i j, σ (Y.J j i) = -Y.J i j) → IsIsoPlane σ B H Y Y₁ → ∃ g : (Fin n₁ → AE F E) → AE F E, Continuous g ∧ ∀ u ∈ unip σ Y H, coC σ Y.J H u - cA σ (coC σ Y.J H u) = g (coA σ Y.J H u) := by
  first | exact @GlobalTheory.ThK.UnipDom.coC_sub_conj_plane | exact GlobalTheory.ThK.UnipDom.coC_sub_conj_plane | (intros; apply GlobalTheory.ThK.UnipDom.coC_sub_conj_plane <;> assumption)
end _root_.GlobalTheory.T
