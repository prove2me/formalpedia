-- Prove2me | solution 1 for GlobalTheory.T.unipotent_coord_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:22:22.953167+00:00
-- url     : https://prove2.me/submissions/038b5b39-eb84-4c28-8a3e-55d7bc13b70e

import Mathlib
import Definitions.hex_a3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordInverse
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_f8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordInverseStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_0d.hex_d9.Thm_GlobalTheory_ThK_UnipDom_PlaneInv_coA_coC_inv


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁), IsCMExt F E σ → (∀ i j, σ (Y.J j i) = -Y.J i j) → IsIsoPlane σ B H Y Y₁ → ∀ u ∈ unip σ Y H, coA σ Y.J H u⁻¹ = -coA σ Y.J H u ∧ coC σ Y.J H u⁻¹ = -cA σ (coC σ Y.J H u) := by
  first | exact @GlobalTheory.ThK.UnipDom.PlaneInv.coA_coC_inv | exact GlobalTheory.ThK.UnipDom.PlaneInv.coA_coC_inv | (intros; apply GlobalTheory.ThK.UnipDom.PlaneInv.coA_coC_inv <;> assumption)
end _root_.GlobalTheory.T
