-- Prove2me | solution 1 for RefractedLevy2010.Bridges.boundedStopMarkFubini
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:06:15.659704+00:00
-- url     : https://prove2.me/submissions/ed52b915-4936-4a9a-add7-2f6b7ca7e048

import Mathlib

open MeasureTheory Set Filter
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (D : Set ℝ) (hD : MeasurableSet D) (hFin : volume D < ⊤) (hDpos : D ⊆ Ici 0)
    (A : Set Ω) (hA : MeasurableSet A) (E Y p : Ω → ℝ) (hE : Measurable E)
    (hY : Measurable Y) (G : ℝ → ℝ) (hG : Measurable G) (hMon : Monotone G)
    (hG0 : ∀ x, 0 ≤ G x) (C b : ℝ)
    (hEb : ∀ ω ∈ A, 0 ≤ E ω ∧ E ω ≤ 1) (hYb : ∀ ω ∈ A, Y ω ≤ b)
    (hEq : ∀ ω ∈ A, p ω = C*G (Y ω) - ∫ y in D, G (Y ω-y)) :
    (∫ ω in A,E ω*p ω ∂P) =
      C*(∫ ω in A,E ω*G (Y ω) ∂P) -
        ∫ y in D, ∫ ω in A,E ω*G (Y ω-y) ∂P := by
  let μ := P.restrict A
  let ν := volume.restrict D
  letI : IsFiniteMeasure ν := ⟨by simpa only [ν,Measure.restrict_apply_univ] using hFin⟩
  let F (z : Ω × ℝ) := E z.1*G (Y z.1-z.2)
  let K (ω : Ω) := E ω*G (Y ω)
  have hFm : Measurable F := (hE.comp measurable_fst).mul
    (hG.comp ((hY.comp measurable_fst).sub measurable_snd))
  have hKm : Measurable K := hE.mul (hG.comp hY)
  have hBound (ω : Ω) (hw : ω ∈ A) (y : ℝ) (hy : 0 ≤ y) :
      0 ≤ E ω*G (Y ω-y) ∧ E ω*G (Y ω-y) ≤ G b := by
    refine ⟨mul_nonneg (hEb ω hw).1 (hG0 _),?_⟩
    exact (mul_le_of_le_one_left (hG0 _) (hEb ω hw).2).trans
      (hMon ((sub_le_self _ hy).trans (hYb ω hw)))
  have hKi : Integrable K μ := (integrable_const (G b)).mono'
    hKm.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem hA (μ := P)] with ω hw
      have h := hBound ω hw 0 le_rfl
      simpa only [K,sub_zero,Real.norm_eq_abs,abs_of_nonneg (by simpa only [sub_zero] using h.1)] using h.2)
  have hFi : Integrable F (μ.prod ν) := (integrable_const (G b)).mono'
    hFm.aestronglyMeasurable (by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hFm.norm measurable_const)).2
      filter_upwards [ae_restrict_mem hA (μ := P)] with ω hw
      filter_upwards [ae_restrict_mem hD (μ := volume)] with y hy
      have h := hBound ω hw y (hDpos hy)
      change ‖E ω*G (Y ω-y)‖ ≤ G b
      rw [Real.norm_eq_abs,abs_of_nonneg h.1]
      exact h.2)
  have hMean : Integrable (fun ω => ∫ y, F (ω,y) ∂ν) μ := hFi.integral_prod_left
  calc
    (∫ ω in A,E ω*p ω ∂P) = ∫ ω, C*K ω - (∫ y,F (ω,y) ∂ν) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hA (μ := P)] with ω hw
      rw [hEq ω hw]
      change E ω*(C*G (Y ω) - ∫ y,G (Y ω-y) ∂ν) = C*(E ω*G (Y ω)) - (∫ y,E ω*G (Y ω-y) ∂ν)
      rw [integral_const_mul]
      ring
    _ = _ := by
      rw [integral_sub (hKi.const_mul C) hMean,integral_const_mul,integral_integral_swap hFi]
