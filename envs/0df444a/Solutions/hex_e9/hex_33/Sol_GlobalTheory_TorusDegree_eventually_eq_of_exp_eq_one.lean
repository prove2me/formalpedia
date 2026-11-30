-- Prove2me | solution 1 for GlobalTheory.TorusDegree.eventually_eq_of_exp_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:28:28.67368+00:00
-- url     : https://prove2.me/submissions/2acf7ff4-cc21-465e-88ee-0bf6dd0f96d5

import Mathlib
import Definitions.hex_8a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingSectionQuotientLimitStatement
import Definitions.hex_bd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogOfExpContinuityStatement
import Definitions.hex_a6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicSectionContinuousLimit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
open GlobalTheory GlobalTheory.TorusDegree
namespace GlobalTheory.TorusDegree
theorem _root_.solution {B : Type} [TopologicalSpace B] (b₀ : B) (n : B → ℂ)
    (hn : ContinuousAt n b₀) (h1 : ∀ b, Complex.exp (n b) = 1) :
    ∀ᶠ b in nhds b₀, n b = n b₀ := by
  have h := Metric.continuousAt_iff'.1 hn 1 one_pos
  filter_upwards [h] with b hb
  have he : Complex.exp (n b - n b₀) = 1 := by rw [Complex.exp_sub, h1, h1, div_one]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 he
  rw [dist_eq_norm, hk] at hb
  have hk0 : k = 0 := by
    by_contra hne
    have h1k : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have : ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ = |(k : ℝ)| * (2 * Real.pi) := by
      simp [abs_of_pos Real.pi_pos]
    rw [this] at hb
    nlinarith [Real.pi_gt_three]
  rw [hk0] at hk
  simpa [sub_eq_zero] using hk
end GlobalTheory.TorusDegree
