-- Prove2me | solution 1 for FoundationsML.ModelSelection.balanced_subgradients_pos_imp_eta_gt_half
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:32:32.558055+00:00
-- url     : https://prove2.me/submissions/36279445-5039-45e3-82ac-3b2f9ae9613c

import Mathlib
import Theorems.hex_e1.hex_e3.Thm_FoundationsML_ModelSelection_subgradient_monotone

open Set

namespace FoundationsML.ModelSelection.SGSAux

/-- For convex `Φ` differentiable at `0`, the derivative is a subgradient at `0`. -/
lemma deriv_subgrad (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ univ Φ) (d : ℝ) (hd : HasDerivAt Φ d 0) :
    ∀ w, Φ 0 + d * (w - 0) ≤ Φ w := by
  intro w
  rcases lt_trichotomy w 0 with hw | hw | hw
  · have := hΦ.slope_le_of_hasDerivWithinAt_Iio (mem_univ w) (mem_univ 0) hw
      hd.hasDerivWithinAt
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    nlinarith
  · subst hw; simp
  · have := hΦ.le_slope_of_hasDerivWithinAt_Ioi (mem_univ 0) (mem_univ w) hw
      hd.hasDerivWithinAt
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    nlinarith

end FoundationsML.ModelSelection.SGSAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.SGSAux in
theorem solution (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ Set.univ Φ) (d : ℝ) (hd : HasDerivAt Φ d 0)
    (hd0 : 0 < d) (η u v₁ v₂ : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (hηh : η ≠ 1 / 2) (hu : 0 < u)
    (hv₁ : ∀ w, Φ (-u) + v₁ * (w - (-u)) ≤ Φ w) (hv₂ : ∀ w, Φ u + v₂ * (w - u) ≤ Φ w)
    (hbal : η * v₁ = (1 - η) * v₂) :
    1 / 2 < η := by
  obtain ⟨h0, h1⟩ := hη
  have hv12 : v₁ ≤ v₂ := subgradient_monotone Φ (-u) u v₁ v₂ (by linarith) hv₁ hv₂
  have hdv : d ≤ v₂ := subgradient_monotone Φ 0 u d v₂ hu (deriv_subgrad Φ hΦ d hd) hv₂
  have hv2 : 0 < v₂ := lt_of_lt_of_le hd0 hdv
  rcases lt_or_gt_of_ne hηh with hlt | hgt
  · have a : η * v₁ ≤ η * v₂ := mul_le_mul_of_nonneg_left hv12 h0
    have b : η * v₂ < (1 - η) * v₂ := mul_lt_mul_of_pos_right (by linarith) hv2
    linarith
  · exact hgt
