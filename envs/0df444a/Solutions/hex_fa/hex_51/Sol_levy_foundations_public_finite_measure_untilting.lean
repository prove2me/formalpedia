-- Prove2me | solution 1 for levy_foundations_public_finite_measure_untilting
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T05:26:28.105867+00:00
-- url     : https://prove2.me/submissions/c0217b10-a896-486e-85cd-6ba000d68c67

import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_26.hex_67.Def_LeanLevy_Levy_LevyKhintchineProof
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

theorem solution
    (η : Measure ℝ) [IsFiniteMeasure η] :
    ∃ ν : Measure ℝ, IsLevyMeasure ν ∧
      ∀ f : BoundedContinuousFunction ℝ ℝ,
        (∃ r > 0, ∀ x, |x| < r → f x = 0) →
        ∃ g : BoundedContinuousFunction ℝ ℝ,
          g 0 = 0 ∧
          (∀ x : ℝ, f x = min (1 : ℝ) (x ^ 2) * g x) ∧
          (∫ x, f x ∂ν) = ∫ x, g x ∂η := by
  classical
  -- Untilting density: reciprocal weight off the origin, zero at the origin.
  set w : ℝ → ℝ≥0∞ :=
    fun x => if x = 0 then 0 else (ENNReal.ofReal (min 1 (x ^ 2)))⁻¹ with hw_def
  have hw0 : w 0 = 0 := by rw [hw_def]; exact if_pos rfl
  have hw_meas : Measurable w := by
    rw [hw_def]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      ((ENNReal.measurable_ofReal.comp
        (measurable_const.min (measurable_id'.pow_const 2))).inv)
  have hw_top : ∀ x, w x < ⊤ := by
    intro x
    by_cases hx : x = 0
    · rw [hx, hw0, lt_top_iff_ne_top]; simp
    · rw [hw_def]
      simp only [hx, if_false]
      rw [lt_top_iff_ne_top]
      exact ENNReal.inv_ne_top.mpr
        (ENNReal.ofReal_pos.mpr (lt_min one_pos (sq_pos_of_ne_zero hx))).ne'
  refine ⟨η.withDensity w, ⟨?_, ?_⟩, ?_⟩
  · -- ν {0} = 0, since the density vanishes at the origin.
    rw [withDensity_apply _ (measurableSet_singleton 0), lintegral_singleton]
    simp [hw0]
  · -- ∫⁻ min(1,x²) ∂ν ≤ η univ < ⊤, since the density cancels the weight.
    have hgm : Measurable fun a : ℝ => ENNReal.ofReal (min 1 (a ^ 2)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.min (measurable_id'.pow_const 2))
    rw [lintegral_withDensity_eq_lintegral_mul _ hw_meas hgm]
    calc ∫⁻ a, (w * fun a => ENNReal.ofReal (min 1 (a ^ 2))) a ∂η
        ≤ ∫⁻ _, 1 ∂η := lintegral_mono fun a => by
          by_cases ha : a = 0
          · rw [ha]; simp [hw0]
          · have hwa : w a = (ENNReal.ofReal (min 1 (a ^ 2)))⁻¹ := by
              rw [hw_def]; exact if_neg ha
            rw [Pi.mul_apply, hwa]
            exact ENNReal.inv_mul_le_one _
      _ = η Set.univ := lintegral_one
      _ < ⊤ := measure_lt_top _ _
  · intro f ⟨r, hr, hf⟩
    have hmin_cont : Continuous fun x : ℝ => min 1 (x ^ 2) :=
      continuous_const.min (continuous_id.pow 2)
    have hmin_ne : ∀ x : ℝ, x ≠ 0 → min 1 (x ^ 2) ≠ 0 := fun x hx =>
      ne_of_gt (lt_min one_pos (sq_pos_of_ne_zero hx))
    have hminr_pos : 0 < min 1 (r ^ 2) := lt_min one_pos (sq_pos_of_pos hr)
    -- g(x) = f(x) / min(1,x²): continuous since f vanishes near 0.
    have hcont : Continuous fun x : ℝ => f x / min 1 (x ^ 2) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x = 0
      · subst hx
        have hev : (fun x : ℝ => f x / min 1 (x ^ 2)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with y hy
          rw [Metric.mem_ball, dist_zero_right] at hy
          show f y / min 1 (y ^ 2) = 0
          rw [hf y hy, zero_div]
        exact (continuousAt_congr hev).mpr continuousAt_const
      · exact f.continuous.continuousAt.div hmin_cont.continuousAt (hmin_ne x hx)
    have hbound : ∀ x : ℝ, ‖f x / min 1 (x ^ 2)‖ ≤ ‖f‖ / min 1 (r ^ 2) := by
      intro x
      by_cases hx : |x| < r
      · rw [hf x hx, zero_div, norm_zero]
        exact div_nonneg (norm_nonneg _) (le_of_lt hminr_pos)
      · push_neg at hx
        have hx0 : x ≠ 0 := by
          intro h
          rw [h, abs_zero] at hx
          exact (not_le.mpr hr) hx
        have hxr : r ^ 2 ≤ x ^ 2 := by
          have h1 : |r| ≤ |x| := by rw [abs_of_pos hr]; exact hx
          rw [← sq_abs r, ← sq_abs x]
          exact pow_le_pow_left₀ (abs_nonneg r) h1 2
        have hmin_le : min 1 (r ^ 2) ≤ min 1 (x ^ 2) := min_le_min le_rfl hxr
        have hminx_pos : 0 < min 1 (x ^ 2) := lt_min one_pos (sq_pos_of_ne_zero hx0)
        rw [norm_div, Real.norm_of_nonneg hminx_pos.le, div_le_iff₀ hminx_pos,
          div_mul_eq_mul_div, le_div_iff₀ hminr_pos]
        exact mul_le_mul (f.norm_coe_le_norm x) hmin_le (le_of_lt hminr_pos)
          (norm_nonneg _)
    have hdist : ∀ x y : ℝ,
        dist (f x / min 1 (x ^ 2)) (f y / min 1 (y ^ 2)) ≤
          2 * (‖f‖ / min 1 (r ^ 2)) := by
      intro x y
      rw [dist_eq_norm]
      calc ‖f x / min 1 (x ^ 2) - f y / min 1 (y ^ 2)‖
          ≤ ‖f x / min 1 (x ^ 2)‖ + ‖f y / min 1 (y ^ 2)‖ := norm_sub_le _ _
        _ ≤ ‖f‖ / min 1 (r ^ 2) + ‖f‖ / min 1 (r ^ 2) :=
            add_le_add (hbound x) (hbound y)
        _ = 2 * (‖f‖ / min 1 (r ^ 2)) := by ring
    refine ⟨⟨⟨fun x => f x / min 1 (x ^ 2), hcont⟩, 2 * (‖f‖ / min 1 (r ^ 2)), hdist⟩, ?_, ?_, ?_⟩
    · show f 0 / min 1 ((0 : ℝ) ^ 2) = 0
      simp
    · intro x
      show f x = min 1 (x ^ 2) * (f x / min 1 (x ^ 2))
      by_cases hx : x = 0
      · subst hx
        have hf0 : f 0 = 0 := hf 0 (by simpa using hr)
        rw [hf0]; simp
      · exact (mul_div_cancel₀ (f x) (hmin_ne x hx)).symm
    · rw [integral_withDensity_eq_integral_toReal_smul hw_meas
        (Filter.Eventually.of_forall hw_top)]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x = 0
      · subst hx
        rw [hw0]
        show (0 : ℝ≥0∞).toReal • f 0 = f 0 / min 1 ((0 : ℝ) ^ 2)
        simp
      · have hm : 0 < min 1 (x ^ 2) := lt_min one_pos (sq_pos_of_ne_zero hx)
        have hwx : w x = (ENNReal.ofReal (min 1 (x ^ 2)))⁻¹ := by
          rw [hw_def]; exact if_neg hx
        show (w x).toReal • f x = f x / min 1 (x ^ 2)
        rw [hwx, ENNReal.toReal_inv, ENNReal.toReal_ofReal hm.le, smul_eq_mul,
          inv_mul_eq_div]
