-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.nonnegative_killed_occupation_real_reward
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:33:42.595654+00:00
-- url     : https://prove2.me/submissions/27d54abc-474d-4e45-88c2-1c120f6d8a0a

import Theorems.hex_04.hex_df.Thm_Kyprianou_Ch08_StageB_killed_occupation_lintegral_transport
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
open Set MeasureTheory Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution {T Ω E : Type} [MeasurableSpace T] [MeasurableSpace Ω]
    [MeasurableSpace E] (μ : Measure T) (P : Measure Ω) [IsFiniteMeasure P] (U : Measure E)
    (Y : T × Ω → E) (C : Set (T × Ω)) (k : T → ℝ)
    (hY : Measurable Y) (hC : MeasurableSet C) (hk : Measurable k) (hkn : 0 ≤ k)
    (hU : ∀ A : Set E, MeasurableSet A → U A =
      ∫⁻ t, ENNReal.ofReal (k t) * P {w | (t,w) ∈ C ∧ Y (t,w) ∈ A} ∂μ)
    (f : E → ℝ) (hf : Measurable f) (hfn : 0 ≤ f) (hfi : Integrable f U)
    (B : ℝ) (hB : 0 ≤ B) (hBn : ∀ t w, (t,w) ∈ C → f (Y (t,w)) ≤ B) :
    let g := fun t => k t * ∫ w in {w | (t,w) ∈ C}, f (Y (t,w)) ∂P
    Integrable g μ ∧ (∫ t, g t ∂μ) = ∫ y, f y ∂U := by
  classical
  intro g
  let J := C.indicator fun z : T × Ω => f (Y z)
  let H := fun z => ENNReal.ofReal (J z)
  have hJm : Measurable J := (hf.comp hY).indicator hC
  have hHm : Measurable H := hJm.ennreal_ofReal
  have hJb (t : T) (w : Ω) : 0 ≤ J (t,w) ∧ J (t,w) ≤ B := by
    by_cases hw : (t,w) ∈ C
    · rw [show J (t,w) = f (Y (t,w)) from indicator_of_mem hw _]
      exact ⟨hfn _, hBn t w hw⟩
    · rw [show J (t,w) = 0 from indicator_of_notMem hw _]
      exact ⟨le_rfl,hB⟩
  have hInt (t : T) : Integrable (fun w => J (t,w)) P := by
    apply Integrable.of_bound (hJm.comp measurable_prodMk_left).aestronglyMeasurable B
    exact Filter.Eventually.of_forall fun w => by
      change ‖J (t,w)‖ ≤ B
      rw [Real.norm_eq_abs, abs_of_nonneg (hJb t w).1]
      exact (hJb t w).2
  have hset (t : T) : (∫ w, J (t,w) ∂P) = ∫ w in {w | (t,w) ∈ C}, f (Y (t,w)) ∂P := by
    have hCt : MeasurableSet {w : Ω | (t,w) ∈ C} := hC.preimage measurable_prodMk_left
    rw [← integral_indicator hCt]
    apply integral_congr_ae
    filter_upwards [] with w
    simp [J, Set.indicator]
  have hlin (t : T) : ENNReal.ofReal (g t) =
      ENNReal.ofReal (k t) * ∫⁻ w, H (t,w) ∂P := by
    change ENNReal.ofReal (k t * ∫ w in {w | (t,w) ∈ C}, f (Y (t,w)) ∂P) = _
    rw [← hset, ENNReal.ofReal_mul (hkn t), ofReal_integral_eq_lintegral_ofReal
      (hInt t) (Filter.Eventually.of_forall fun w => (hJb t w).1)]
  have hgn (t : T) : 0 ≤ g t := by
    change 0 ≤ k t * ∫ w in {w | (t,w) ∈ C}, f (Y (t,w)) ∂P
    exact mul_nonneg (hkn t) (integral_nonneg fun w => hfn _)
  have hg : Measurable g := by
    have he : g = fun t => (ENNReal.ofReal (k t) * ∫⁻ w, H (t,w) ∂P).toReal :=
      funext fun t => by rw [← hlin, ENNReal.toReal_ofReal (hgn t)]
    rw [he]
    exact ENNReal.measurable_toReal.comp (hk.ennreal_ofReal.mul hHm.lintegral_prod_right')
  have hE := killed_occupation_lintegral_transport μ P U Y C (fun t => ENNReal.ofReal (k t))
    hY hC hk.ennreal_ofReal hU (fun y => ENNReal.ofReal (f y)) hf.ennreal_ofReal
  have he : (∫⁻ t, ENNReal.ofReal (g t) ∂μ) = ∫⁻ y, ENNReal.ofReal (f y) ∂U := by
    rw [hE]
    apply lintegral_congr
    intro t
    rw [hlin]
    congr 1
    apply lintegral_congr
    intro w
    by_cases hw : (t,w) ∈ C <;> simp [H, J, Set.indicator, hw]
  have hgi : HasFiniteIntegral g μ := by
    apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hgn)).mpr
    rw [he]
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hfn)).mp hfi.2
  exact ⟨⟨hg.aestronglyMeasurable,hgi⟩, by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hgn) hg.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hfn) hf.aestronglyMeasurable, he]⟩
