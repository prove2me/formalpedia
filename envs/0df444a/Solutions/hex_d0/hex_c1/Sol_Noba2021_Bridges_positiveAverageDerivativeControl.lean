-- Prove2me | solution 1 for Noba2021.Bridges.positiveAverageDerivativeControl
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:26:44.601788+00:00
-- url     : https://prove2.me/submissions/7df3746e-33e5-4d6e-8b99-7e1dee903b4a

import Theorems.hex_f4.hex_fd.Thm_Noba2021_Bridges_positiveIntervalAverageDerivative
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε) (L : ℝ≥0)
    (hL : LipschitzWith L f) : 
    let A (x : ℝ) := (∫ s in ε..2*ε, f (x+s))/ε
    (∀ x, |deriv A x| ≤ (L:ℝ)) ∧ LipschitzWith (2*L/ε.toNNReal) (deriv A) := by
  dsimp only
  let A (x : ℝ) := (∫ s in ε..2*ε, f (x+s))/ε
  have H := (Noba2021.Bridges.positiveIntervalAverageDerivative f ε hL.continuous).1
  have hD (x : ℝ) : deriv A x=(f (x+2*ε)-f (x+ε))/ε := (H x).deriv
  have h (x y : ℝ) : |f x-f y| ≤ (L:ℝ)*|x-y| := by
    simpa only [Real.dist_eq] using hL.dist_le_mul x y
  constructor
  · intro x
    rw [hD,abs_div,abs_of_pos hε]
    apply (div_le_iff₀ hε).2
    simpa only [show x+2*ε-(x+ε)=ε by ring,abs_of_pos hε] using h (x+2*ε) (x+ε)
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,Real.dist_eq,hD,hD,← sub_div,abs_div,abs_of_pos hε]
    have h₁ := h (x+2*ε) (y+2*ε)
    have h₂ := h (y+ε) (x+ε)
    rw [show x+2*ε-(y+2*ε)=x-y by ring] at h₁
    rw [show y+ε-(x+ε)=-(x-y) by ring,abs_neg] at h₂
    have H' := abs_add_le (f (x+2*ε)-f (y+2*ε)) (f (y+ε)-f (x+ε))
    have hN : |(f (x+2*ε)-f (x+ε))-(f (y+2*ε)-f (y+ε))| ≤ 2*(L:ℝ)*|x-y| := by
      rw [show (f (x+2*ε)-f (x+ε))-(f (y+2*ε)-f (y+ε)) =
        (f (x+2*ε)-f (y+2*ε))+(f (y+ε)-f (x+ε)) by ring]
      linarith
    have hz : ((2*L/ε.toNNReal:ℝ≥0):ℝ)=2*(L:ℝ)/ε := by
      push_cast
      rw [Real.coe_toNNReal _ hε.le]
    rw [hz]
    apply (div_le_iff₀ hε).2
    exact hN.trans_eq (by field_simp [hε.ne'] <;> ring)
