-- Prove2me | solution 1 for GlobalTheory.T.fourier_modulated_schwartz_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:22:24.737678+00:00
-- url     : https://prove2.me/submissions/83dfc5a9-d852-49f9-8795-7f9eb98d63c3

import Mathlib
import Definitions.hex_47.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierModulatedSchwartzBounds
import Mathlib
import Definitions.hex_23.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierModulatedSchwartzBoundsStatement
import Theorems.hex_15.hex_e0.Thm_GlobalTheory_SchwartzCharMul_exists_charMul_schwartz_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (g : SchwartzMap V ℂ),
    ∃ H : (V →L[ℝ] ℝ) → SchwartzMap V ℂ, (∀ ξ x, H ξ x = Complex.exp ((ξ x : ℂ) * Complex.I) * g x) ∧
      ∀ k n : ℕ, ∃ C : ℝ, ∀ ξ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (H ξ) x‖ ≤ C * (1 + ‖ξ‖) ^ n := by
  first | exact @GlobalTheory.SchwartzCharMul.exists_charMul_schwartz_bound | exact GlobalTheory.SchwartzCharMul.exists_charMul_schwartz_bound | (intros; apply GlobalTheory.SchwartzCharMul.exists_charMul_schwartz_bound <;> assumption)
end _root_.GlobalTheory.T
