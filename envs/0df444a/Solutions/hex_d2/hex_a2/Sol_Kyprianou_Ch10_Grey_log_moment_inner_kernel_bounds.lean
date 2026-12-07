-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.log_moment_inner_kernel_bounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T14:19:30.16951+00:00
-- url     : https://prove2.me/submissions/e598efb8-1092-4c70-9e51-0214e4c24ad1

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

theorem solution (v : ℝ) (hv0 : 0 ≤ v) :
    let F := fun x : ℝ => (Real.exp (-x) - 1 + x) / x^2
    let H := ∫ x in Ioc (0 : ℝ) v, F x ∂volume
    0 ≤ H ∧ H ≤ v/2 ∧
      (∫⁻ x in Ioc (0 : ℝ) v, ENNReal.ofReal (F x) ∂volume) = ENNReal.ofReal H ∧
      (2 ≤ v → (1/2 : ℝ)*Real.log (v/2) ≤ H ∧ H ≤ 1 + Real.log (v/2)) := by
  let F := fun x : ℝ => (Real.exp (-x) - 1 + x) / x^2
  have hF (x : ℝ) (hx : 0 < x) : 0 ≤ F x ∧ F x ≤ 1/2 := by
    have hn : 0 ≤ Real.exp (-x) - 1 + x := by linarith [Real.add_one_le_exp (-x)]
    refine ⟨div_nonneg hn (sq_nonneg _), (div_le_iff₀ (sq_pos_of_pos hx)).mpr ?_⟩
    let f : ℝ → ℝ := fun y => y^2/2 - (Real.exp (-y) - 1 + y)
    let d : ℝ → ℝ := fun y => y + Real.exp (-y) - 1
    have hmono : MonotoneOn f (Icc 0 x) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc 0 x)
      · exact (by dsimp [f]; fun_prop : Continuous f).continuousOn
      · rw [interior_Icc]
        intro y hy
        apply ((((hasDerivAt_id y).pow 2).div_const 2).sub
          ((((hasDerivAt_id y).neg.exp).sub_const 1).add (hasDerivAt_id y))).hasDerivWithinAt.congr_deriv
        simp [d,Pi.neg_apply]
        ring
      · rw [interior_Icc]
        intro y hy
        dsimp [d]
        linarith [Real.add_one_le_exp (-y)]
    have h := hmono ⟨le_rfl,hx.le⟩ ⟨hx.le,le_rfl⟩ hx.le
    simp [f] at h
    linarith
  have hI (a b : ℝ) (ha : 0 ≤ a) : IntegrableOn F (Ioc a b) := by
    have H : IntegrableOn (fun _ : ℝ => (1/2 : ℝ)) (Ioc a b) :=
      integrableOn_const (C := (1/2 : ℝ)) (by simp [Real.volume_Ioc])
    refine H.mono' (show Measurable F from by unfold F; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hF x (lt_of_le_of_lt ha hx.1)).1]
    exact (hF x (lt_of_le_of_lt ha hx.1)).2
  have hNonneg (y : ℝ) : 0 ≤ ∫ x in Ioc (0 : ℝ) y, F x ∂volume :=
    setIntegral_nonneg measurableSet_Ioc fun x hx => (hF x hx.1).1
  have hLin (y : ℝ) (hy : 0 ≤ y) : (∫ x in Ioc (0 : ℝ) y, F x ∂volume) ≤ y/2 := by
    calc
      _ ≤ ∫ _ in Ioc (0 : ℝ) y, (1/2 : ℝ) ∂volume :=
        setIntegral_mono_on (hI 0 y le_rfl) (integrableOn_const (by simp [Real.volume_Ioc]))
          measurableSet_Ioc fun x hx => (hF x hx.1).2
      _ = y/2 := by simp [measureReal_def,Real.volume_Ioc,hy,div_eq_mul_inv]
  refine ⟨hNonneg v,hLin v hv0,?_,?_⟩
  · symm
    exact ofReal_integral_eq_lintegral_ofReal (hI 0 v le_rfl) (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0 : ℝ) v) measurableSet_Ioc] with x hx
      exact (hF x hx.1).1)
  intro hv
  have hAB : (∫ x in Ioc (0 : ℝ) v, F x ∂volume) =
      (∫ x in Ioc (0 : ℝ) 2, F x ∂volume) + ∫ x in Ioc (2 : ℝ) v, F x ∂volume := by
    rw [← intervalIntegral.integral_of_le (show 0 ≤ v by linarith),
      ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 by norm_num),
      ← intervalIntegral.integral_of_le hv]
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2)).mpr (hI 0 2 le_rfl))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hv).mpr (hI 2 v (by norm_num)))
  have hSmall0 : 0 ≤ ∫ x in Ioc (0 : ℝ) 2, F x ∂volume :=
    setIntegral_nonneg measurableSet_Ioc fun x hx => (hF x hx.1).1
  have hSmall1 : (∫ x in Ioc (0 : ℝ) 2, F x ∂volume) ≤ 1 := by
    calc
      _ ≤ ∫ _ in Ioc (0 : ℝ) 2, (1/2 : ℝ) ∂volume :=
        setIntegral_mono_on (hI 0 2 le_rfl) (integrableOn_const (by simp [Real.volume_Ioc]))
          measurableSet_Ioc fun x hx => (hF x hx.1).2
      _ = 1 := by simp [Real.volume_Ioc, measureReal_def]
  have hInv : IntegrableOn (fun x : ℝ => 1/x) (Ioc 2 v) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hv).mp
      (ContinuousOn.intervalIntegrable (by
        refine continuousOn_const.div continuous_id.continuousOn ?_
        intro x hx
        rw [uIcc_of_le hv] at hx
        have H : (2 : ℝ) ≤ x := hx.1
        linarith))
  have hL (x : ℝ) (hx : x ∈ Ioc (2 : ℝ) v) : (1/2 : ℝ)*(1/x) ≤ F x ∧ F x ≤ 1/x := by
    have hxp : 0 < x := by linarith [hx.1]
    have hx2 : 2 < x := hx.1
    have he := (Real.exp_pos (-x)).le
    have he' : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hxp.le)
    dsimp [F]
    constructor
    · apply (le_div_iff₀ (sq_pos_of_pos hxp)).mpr
      have H : (1/2 : ℝ)*(1/x)*x^2 = x/2 := by field_simp [hxp.ne']
      rw [H]
      linarith
    · apply (div_le_iff₀ (sq_pos_of_pos hxp)).mpr
      have H : 1/x*x^2 = x := by field_simp [hxp.ne']
      rw [H]
      linarith
  have hLog : (∫ x in Ioc (2 : ℝ) v, 1/x ∂volume) = Real.log (v/2) := by
    rw [← intervalIntegral.integral_of_le hv]
    exact integral_one_div_of_pos (by norm_num) (by linarith)
  have hBig0 := setIntegral_mono_on (hInv.const_mul (1/2 : ℝ)) (hI 2 v (by norm_num)) measurableSet_Ioc (fun x hx => (hL x hx).1)
  have hBig1 := setIntegral_mono_on (hI 2 v (by norm_num)) hInv measurableSet_Ioc (fun x hx => (hL x hx).2)
  rw [integral_const_mul,hLog] at hBig0
  rw [hLog] at hBig1
  change _ ≤ (∫ x in Ioc (0 : ℝ) v, F x ∂volume) ∧ _ 
  rw [hAB]
  constructor <;> linarith
