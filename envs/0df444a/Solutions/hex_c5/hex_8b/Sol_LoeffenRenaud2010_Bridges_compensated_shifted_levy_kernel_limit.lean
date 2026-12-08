-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.compensated_shifted_levy_kernel_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:02:25.524213+00:00
-- url     : https://prove2.me/submissions/3f82d4ef-d857-4bbb-834c-218aa2b2991f

import Theorems.hex_1f.hex_93.Thm_AvramDividend_Classical_exp_neg_remainder_bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (θ : ℝ) (hθ : 0 ≤ θ)
    (hν : ∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂ν < ⊤)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    let z := fun n (y : ℝ) => min (y+δ n) 0
    Tendsto (fun n => ∫ y in Iio (0 : ℝ), Real.exp (θ*z n y)-1 -
          θ*z n y*((Iio (0 : ℝ) ∩ Ioi (-1 : ℝ)).indicator (fun _ => (1 : ℝ)) y) ∂ν)
      atTop (𝓝 (∫ y in Iio (0 : ℝ), Real.exp (θ*y)-1 -
          θ*y*((Iio (0 : ℝ) ∩ Ioi (-1 : ℝ)).indicator (fun _ => (1 : ℝ)) y) ∂ν)) := by
  let μ := ν.restrict (Iio (0 : ℝ))
  let z := fun n (y : ℝ) => min (y+δ n) 0
  let J := Iio (0 : ℝ) ∩ Ioi (-1 : ℝ)
  let c := J.indicator (fun _ => (1 : ℝ))
  let F := fun (n : ℕ) (y : ℝ) => Real.exp (θ*z n y)-1-θ*z n y*c y
  let G := fun y : ℝ => Real.exp (θ*y)-1-θ*y*c y
  let B := fun y : ℝ => min 1 (y^2)
  let C := max 1 (θ^2)
  have hc : Measurable c := measurable_const.indicator (measurableSet_Iio.inter measurableSet_Ioi)
  have hB (y : ℝ) : 0 ≤ B y := le_min zero_le_one (sq_nonneg _)
  have hBI : Integrable B ν :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((measurable_const.min (measurable_id.pow_const (2 : ℕ)) (α := ℝ)).aestronglyMeasurable)
      (Eventually.of_forall hB)).1 hν.ne
  change Tendsto (fun n => ∫ y, F n y ∂μ) atTop (𝓝 (∫ y, G y ∂μ))
  apply tendsto_integral_of_dominated_convergence (fun y => C*B y)
  · intro n
    have hz : Measurable (z n) := (measurable_id.add_const _).min measurable_const
    have ht := hz.const_mul θ
    exact (((Real.continuous_exp.measurable.comp ht).sub measurable_const).sub (ht.mul hc)).aestronglyMeasurable
  · exact (hBI.mono_measure Measure.restrict_le_self).const_mul C
  · intro n
    filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Iio (a := (0 : ℝ)))] with y hy
    change y < 0 at hy
    have hz : z n y ≤ 0 := min_le_right _ _
    have hyz : y ≤ z n y := le_min (le_add_of_nonneg_right (hδ n)) hy.le
    have hs : θ*z n y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ hz
    by_cases h : -1 < y
    · have hJ : y ∈ J := ⟨hy,h⟩
      have hB' : B y = y^2 := by dsimp [B]; rw [min_eq_right (by nlinarith)]
      have hh := AvramDividend.Classical.exp_neg_remainder_bounds (θ*z n y) hs
      simp only [F,c,Set.indicator_of_mem hJ,mul_one,Real.norm_eq_abs,abs_of_nonneg hh.1,hB']
      have hzz : (z n y)^2 ≤ y^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hyz) (show 0 ≤ -y-z n y by linarith)]
      exact hh.2.trans ((by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hzz (sq_nonneg θ) :
        (θ*z n y)^2 ≤ θ^2*y^2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg y)))
    · have hJ : y ∉ J := fun hy' => h hy'.2
      have hB' : B y = 1 := by dsimp [B]; rw [min_eq_left (by nlinarith)]
      have he := Real.exp_le_one_iff.mpr hs
      simp only [F,c,Set.indicator_of_notMem hJ,mul_zero,sub_zero,Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr he),hB',mul_one]
      exact (by linarith [Real.exp_nonneg (θ*z n y)] : -(Real.exp (θ*z n y)-1) ≤ 1).trans (le_max_left _ _)
  · filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Iio (a := (0 : ℝ)))] with y hy
    change y < 0 at hy
    have hz : Tendsto (fun n => z n y) atTop (𝓝 y) := by
      simpa only [z,add_zero,min_eq_left hy.le] using (hδ0.const_add y).min
        (tendsto_const_nhds (x := (0 : ℝ)))
    have hh := hz.const_mul θ
    exact ((Real.continuous_exp.continuousAt.tendsto.comp hh).sub tendsto_const_nhds).sub (hh.mul_const (c y))
