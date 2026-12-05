-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m81_conditional_passage_limit_of_early_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:17:41.038671+00:00
-- url     : https://prove2.me/submissions/a720b00f-ff72-4e20-acc7-e57eb560f6e6

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Topology

/-- Combining a late-crossing tilt with a strictly faster early-crossing bound. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Set Ω) (hA : NullMeasurableSet A P)
    (L : ℝ → Set Ω) (hL : Monotone L)
    (hLm : ∀ a, NullMeasurableSet (L a) P)
    (hcover : (⋃ a, L a) = univ)
    (w : Ω → ℝ) (hw : Integrable w P)
    (N p E : ℝ → ℝ) (φ κ C : ℝ) (hgap : φ < κ)
    (hd : ∀ᶠ a in atTop, p a = Real.exp (-(φ * a)))
    (hs : ∀ᶠ a in atTop,
      N a = E a + Real.exp (-(φ * a)) * (∫ ω in A ∩ L a, w ω ∂P))
    (he : ∀ᶠ a in atTop, 0 ≤ E a ∧ E a ≤ Real.exp (C - κ * a)) :
    Tendsto (fun a => N a / p a) atTop (𝓝 (∫ ω in A, w ω ∂P)) := by
  have hsets : (⋃ a : ℝ, A ∩ L a) = A := by rw [← inter_iUnion, hcover, inter_univ]
  have htilt : Tendsto (fun a : ℝ => ∫ ω in A ∩ L a, w ω ∂P) atTop
      (𝓝 (∫ ω in A, w ω ∂P)) := by
    have ht := tendsto_setIntegral_of_monotone₀ (s := fun a => A ∩ L a)
      (fun a => hA.inter (hLm a)) (fun _ _ hab =>
        inter_subset_inter_right _ (hL hab)) hw.integrableOn
    rwa [hsets] at ht
  have hκ : Tendsto (fun a : ℝ => (κ - φ) * a) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (sub_pos.mpr hgap)).2 tendsto_id
  have hbound : Tendsto (fun a : ℝ => Real.exp (C - (κ - φ) * a)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hκ).const_mul (Real.exp C)
    simpa only [Function.comp_apply, mul_zero, sub_eq_add_neg, Real.exp_add] using h
  have herr : Tendsto (fun a : ℝ => E a / Real.exp (-(φ * a))) atTop (𝓝 0) := by
    refine squeeze_zero' (he.mono fun a ha => div_nonneg ha.1 (Real.exp_pos _).le) ?_ hbound
    filter_upwards [he] with a ha
    calc
      E a / Real.exp (-(φ * a)) ≤ Real.exp (C - κ * a) / Real.exp (-(φ * a)) :=
        div_le_div_of_nonneg_right ha.2 (Real.exp_pos _).le
      _ = Real.exp (C - (κ - φ) * a) := by rw [← Real.exp_sub]; congr 1; ring
  simpa only [zero_add] using (herr.add htilt).congr' (by
    filter_upwards [hd, hs] with a hda hsa
    change E a / Real.exp (-(φ * a)) + (∫ ω in A ∩ L a, w ω ∂P) = N a / p a
    rw [hda, hsa, add_div, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)])
