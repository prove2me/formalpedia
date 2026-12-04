-- Prove2me | solution 1 for PositivityTheory.ThKF0.RealL.Test.map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:29:05.93521+00:00
-- url     : https://prove2.me/submissions/6ebf429d-f940-4495-b68d-c1b181fdf540

import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
import Definitions.hex_36.hex_8e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_HasDerivAtEc
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory
open scoped Real ContDiff RealInnerProductSpace FourierTransform
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.RealL
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E]
namespace PositivityTheory.ThKF0.RealL
namespace Test
theorem _root_.solution {S S' : Set (E × E)} (h : Test S) (U : SchwartzMap E ℂ →L[ℂ] SchwartzMap E ℂ) (hU : Function.Surjective U)
    (φ : E × E → E × E) (hφ : ∀ w f g, Rel w f g → Rel (φ w) (U f) (U g)) (hS : ∀ w ∈ S, φ w ∈ S') : Test S' := by
  obtain ⟨f₀, h⟩ := h
  refine ⟨U f₀, fun T hT h0 => ?_⟩
  have := h (T.comp U) (fun w hw f g hr => hT _ (hS w hw) _ _ (hφ w f g hr)) h0
  ext f
  obtain ⟨f, rfl⟩ := hU f
  exact DFunLike.congr_fun this f
end Test
end PositivityTheory.ThKF0.RealL
