-- Prove2me | solution 1 for P2M_GlobalTheory_T_projective_tensor_of_fibre_projective__49e28f4d3f37
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T23:04:13.847178+00:00
-- url     : https://prove2.me/submissions/2b588761-b86b-4630-a0f2-5da96da2c62a

import Mathlib
import Definitions.hex_07.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveTensorOfFibreProjective
import Mathlib
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorModOfTmul
import Definitions.hex_e2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveTensorOfFibreProjectiveStatement
import Theorems.hex_ed.hex_18.Thm_GlobalTheory_HTSummand_projective_tensor_of_fibre_projective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C k B : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] [Field k] [CommRing B] (σ : C →+* k), Function.Surjective σ → ∀ (H V : Type 1) [AddCommGroup H] [Module C H] [AddCommGroup V] [Module k V] (ρ : B →+* Module.End C H) (ρ' : B →+* Module.End k V) (f : H →ₛₗ[σ] V), Module.Finite C H → Module.Projective C H → Function.Surjective f → (∀ h, f h = 0 → h ∈ RingHom.ker σ • (⊤ : Submodule C H)) → (∀ x h, f (ρ x h) = ρ' x (f h)) → (letI := GlobalTheory.HTSummand.tensorModOf ρ'; Module.Projective (k ⊗[ℤ] B) V) → letI := GlobalTheory.HTSummand.tensorModOf ρ; Module.Projective (C ⊗[ℤ] B) H := by
  first | exact @GlobalTheory.HTSummand.projective_tensor_of_fibre_projective | exact GlobalTheory.HTSummand.projective_tensor_of_fibre_projective | (intros; apply GlobalTheory.HTSummand.projective_tensor_of_fibre_projective <;> assumption)
end _root_.GlobalTheory.T
