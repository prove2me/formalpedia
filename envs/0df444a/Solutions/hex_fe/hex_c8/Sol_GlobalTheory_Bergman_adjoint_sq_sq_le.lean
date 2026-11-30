-- Prove2me | solution 1 for GlobalTheory.Bergman.adjoint_sq_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:51:29.222504+00:00
-- url     : https://prove2.me/submissions/ba93df32-a63c-45b6-ae6c-a1ba147912e5

import Mathlib
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FiniteAndFinrankLeOfPointwise

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Bergman
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
namespace GlobalTheory.Bergman
theorem _root_.solution [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] (l : V →ₗ[ℂ] E)
    {e : E} (he : ‖e‖ = 1) :
    ‖LinearMap.adjoint l e‖ ^ 2 ≤ ‖l (LinearMap.adjoint l e)‖ := by
  have h1 : ⟪LinearMap.adjoint l e, LinearMap.adjoint l e⟫_ℂ
      = ⟪e, l (LinearMap.adjoint l e)⟫_ℂ := LinearMap.adjoint_inner_left _ _ _
  have h2 := norm_inner_le_norm (𝕜 := ℂ) e (l (LinearMap.adjoint l e))
  rw [← h1, inner_self_eq_norm_sq_to_K, he, one_mul] at h2
  simpa using h2
end GlobalTheory.Bergman
