-- Prove2me | solution 1 for GlobalTheory.T.smooth_vanishing_hyperplanes_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:07:05.09559+00:00
-- url     : https://prove2.me/submissions/472a5cda-accd-4f6b-8ed4-d7ad6b53fa64

import Mathlib
import Definitions.hex_49.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothVanishingHyperplanesFactor
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothVanishingHyperplanesFactorStatement
import Theorems.hex_a2.hex_47.Thm_GlobalTheory_smooth_div_prod_linear_forms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : ℕ} (L : Finset (A0 k)) (N : A0 k → ℂ), (∀ b ∈ L, b ≠ 0) → (∀ b ∈ L, ∀ b' ∈ L, b ≠ b' → ∀ r : ℝ, b' ≠ r • b) →
  ContDiff ℝ ∞ N → (∀ b ∈ L, ∀ x, ⟪x, b⟫_ℝ = 0 → N x = 0) →
  ∃ F : A0 k → ℂ, ContDiff ℝ ∞ F ∧ ∀ x, N x = (∏ b ∈ L, (⟪x, b⟫_ℝ : ℂ)) * F x := by
  first | exact @GlobalTheory.smooth_div_prod_linear_forms | exact GlobalTheory.smooth_div_prod_linear_forms | (intros; apply GlobalTheory.smooth_div_prod_linear_forms <;> assumption)
end _root_.GlobalTheory.T
