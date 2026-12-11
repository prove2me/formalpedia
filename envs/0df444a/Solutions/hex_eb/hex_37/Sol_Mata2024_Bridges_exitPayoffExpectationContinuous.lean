-- Prove2me | solution 1 for Mata2024.Bridges.exitPayoffExpectationContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:50:49.504855+00:00
-- url     : https://prove2.me/submissions/f0bf8bfb-fee7-4f74-b6eb-c4e0d094b129

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (T : ℝ→A→ℝ≥0∞) (V : A→ℝ≥0∞) (Y : A→ℝ)
    (hmT : ∀ x,Measurable (T x)) (hmV : Measurable V) (hmY : Measurable Y)
    (f : ℝ→ℝ) (hmf : Measurable f) (C : ℝ) (hf : ∀ y,‖f y‖≤C)
    (x : ℝ) (hx : ∀ᵐ a ∂μ, ContinuousAt (fun y => T y a) x)
    (hV : ∀ᵐ a ∂μ,V a≠T x a) (hc : ∀ᵐ a ∂μ,ContinuousAt f (x+Y a)) :
    ContinuousAt (fun y => ∫ a,if V a<T y a then f (y+Y a) else 0 ∂μ) x := by
  let G (y : ℝ) (a : A) := if V a<T y a then f (y+Y a) else 0
  have hm (y : ℝ) : Measurable (G y) := Measurable.ite
    (measurableSet_lt hmV (hmT y)) (hmf.comp (measurable_const.add hmY)) measurable_const
  have h (y : ℝ) (a : A) : ‖G y a‖ ≤ C := by
    unfold G
    split
    · exact hf _
    · rw [norm_zero]; exact (norm_nonneg (f 0)).trans (hf 0)
  change Tendsto (fun y => ∫ a,G y a ∂μ) (𝓝 x) (𝓝 (∫ a,G x a ∂μ))
  apply tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall (fun y => (hm y).aestronglyMeasurable))
    ⟨C,Eventually.of_forall (fun y => ae_of_all _ (h y))⟩
  filter_upwards [hx,hV,hc] with a ha hv hf₀
  rcases hv.lt_or_gt with h|h
  · have H : ∀ᶠ y in 𝓝 x,V a<T y a := ha.eventually_const_lt h
    have H₀ : Tendsto (fun y : ℝ => y+Y a) (𝓝 x) (𝓝 (x+Y a)) :=
      (continuous_id.add continuous_const).tendsto x
    have hG : G x a=f (x+Y a) := if_pos h
    rw [hG]
    exact (hf₀.tendsto.comp H₀).congr' (H.mono (fun _ hy => (if_pos hy).symm))
  · have H : ∀ᶠ y in 𝓝 x,T y a<V a := ha.eventually_lt_const h
    have hG : G x a=0 := if_neg h.not_gt
    rw [hG]
    exact tendsto_const_nhds.congr' (H.mono (fun _ hy => (if_neg hy.not_gt).symm))
