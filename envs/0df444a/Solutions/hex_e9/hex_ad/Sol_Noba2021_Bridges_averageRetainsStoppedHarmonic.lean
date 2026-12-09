-- Prove2me | solution 1 for Noba2021.Bridges.averageRetainsStoppedHarmonic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:32:16.327026+00:00
-- url     : https://prove2.me/submissions/98306175-a993-429f-bbb9-40e3e6461b99

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun s : ℝ => s) μ)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w)
    (Z b : Ω → ℝ) (hZ : Measurable Z) (hZI : Integrable Z P) (hb : Measurable b)
    (hb₀ : ∀ ω, 0 ≤ b ω) (hb₁ : ∀ ω, b ω ≤ 1) (x : ℝ)
    (h : ∀ᵐ s ∂μ, w (x+s) = ∫ ω, b ω*w (x+s+Z ω) ∂P) :
    let A (y : ℝ) := ∫ s, w (y+s) ∂μ
    Integrable (fun ω => b ω*A (x+Z ω)) P ∧ A x = ∫ ω, b ω*A (x+Z ω) ∂P := by
  dsimp only
  let A (y : ℝ) := ∫ s, w (y+s) ∂μ
  let g (p : ℝ × Ω) := b p.2*w (x+p.1+Z p.2)
  let H (p : ℝ × Ω) := |w x|+(L:ℝ)*|p.1|+(L:ℝ)*|Z p.2|
  have hg : Measurable g := (hb.comp measurable_snd).mul
    (hw.continuous.measurable.comp ((measurable_const.add measurable_fst).add (hZ.comp measurable_snd)))
  have hH : Integrable H (μ.prod P) := ((integrable_const _).add ((hμ.abs.comp_fst P).const_mul _)).add
    ((hZI.abs.comp_snd μ).const_mul _)
  have hwB (p : ℝ × Ω) : |w (x+p.1+Z p.2)|≤H p := by
    have H₁ := hw.norm_sub_le (x+p.1+Z p.2) (x+p.1)
    have H₂ := hw.norm_sub_le (x+p.1) x
    simp only [Real.norm_eq_abs,add_sub_cancel_left] at H₁ H₂
    unfold H
    linarith [abs_sub_abs_le_abs_sub (w (x+p.1+Z p.2)) (w (x+p.1)),
      abs_sub_abs_le_abs_sub (w (x+p.1)) (w x)]
  have hgI : Integrable g (μ.prod P) := hH.mono' hg.aestronglyMeasurable <|
    Eventually.of_forall (fun p => by
      change ‖b p.2*w (x+p.1+Z p.2)‖≤H p
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hb₀ p.2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb₁ p.2)).trans (hwB p))
  have he (ω : Ω) : (∫ s, g (s,ω) ∂μ)=b ω*A (x+Z ω) := by
    simp only [g,A,← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall (fun s => ?_)
    change b ω*w (x+s+Z ω)=b ω*w (x+Z ω+s)
    rw [show x+s+Z ω=x+Z ω+s by ring]
  refine ⟨?_,?_⟩
  · have H' := hgI.integral_prod_right
    exact (funext he) ▸ H'
  · change (∫ s, w (x+s) ∂μ)=_
    exact (integral_congr_ae h).trans ((integral_integral_swap hgI).trans
      (integral_congr_ae (Eventually.of_forall he)))
