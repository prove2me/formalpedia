-- Prove2me | solution 1 for GlobalTheory.T.tendsto_integral_shifted_segment_zero_of_exp_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:20:39.716125+00:00
-- url     : https://prove2.me/submissions/51a31418-c7d4-4ab9-89a9-b37621425ed7

import Mathlib
import Definitions.hex_cb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TopSideIntegralTendstoZero
import Definitions.hex_a7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TopSideIntegralTendstoZeroStatement
import Theorems.hex_55.hex_0f.Thm_GlobalTheory_top_side_integral_tendsto_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℂ → ℂ) (K c : ℝ) (m : ℕ) (τ : ℂ), ContinuousOn g {z : ℂ | 0 < z.im} → 0 < c →
    (∀ z : ℂ, 1 ≤ z.im → ‖g z‖ ≤ K * Real.exp (-c * z.im) * (1 + ‖z‖) ^ m) → 1 ≤ τ.im →
    Tendsto (fun S : ℝ => ∫ t in (0:ℝ)..1, g (Complex.I + t * (τ - Complex.I) + S * Complex.I)) atTop (𝓝 0) := by
  first | exact @GlobalTheory.top_side_integral_tendsto_zero | exact GlobalTheory.top_side_integral_tendsto_zero | (intros; apply GlobalTheory.top_side_integral_tendsto_zero <;> assumption)
end _root_.GlobalTheory.T
