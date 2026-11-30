-- Prove2me | solution 1 for exists_rungeBump_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:51:04.316062+00:00
-- url     : https://prove2.me/submissions/174a1b70-a511-4599-acbc-c3b3eda3725e

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_f5.hex_81.Thm_continuous_fbWave
public import Theorems.hex_21.hex_84.Thm_fbWave_zero_zero
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_c2.hex_0a.Thm_contDiff_rungeBump
public import Theorems.hex_4b.hex_d4.Thm_rungeBump_nonneg
public import Theorems.hex_a5.hex_8e.Thm_rungeBump_zero
public import Theorems.hex_00.hex_69.Thm_rungeBump_eq_zero
public import Theorems.hex_8a.hex_dc.Thm_hasCompactSupport_rungeBump
public import Theorems.hex_2c.hex_5e.Thm_hasCompactSupport_rungeBumpC

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (k : ℝ) :
    ∃ ρk > 0, ∀ ρ1 ∈ Ioc 0 ρk, ∫ y, (rungeBump ρ1 y : ℂ) * fbWave k 0 y ≠ 0 := by
  have hc : ContinuousAt (fbWave k 0) 0 := (continuous_fbWave k 0).continuousAt
  obtain ⟨ρk, hρk, hball⟩ := Metric.continuousAt_iff.1 hc (1 / 2) (by norm_num)
  refine ⟨ρk, hρk, fun ρ1 hρ1 hzero => ?_⟩
  have hρ0 := hρ1.1
  set χ : ℂ → ℝ := rungeBump ρ1
  have hχc : Continuous χ := (contDiff_rungeBump ρ1 (n := 0)).continuous
  have hχs : HasCompactSupport χ := hasCompactSupport_rungeBump hρ0
  have hIpos : 0 < ∫ y, χ y :=
    hχc.integral_pos_of_hasCompactSupport_nonneg_nonzero hχs (rungeBump_nonneg ρ1)
      (x := 0) (by simp [χ, rungeBump_zero])
  have hJ1 : Continuous fun y => fbWave k 0 y - 1 := (continuous_fbWave k 0).sub continuous_const
  have i1 : Integrable fun y => (χ y : ℂ) * (fbWave k 0 y - 1) :=
    ((continuous_ofReal.comp hχc).mul hJ1).integrable_of_hasCompactSupport
      (hasCompactSupport_rungeBumpC hρ0).mul_right
  have i2 : Integrable fun y => (χ y : ℂ) :=
    (continuous_ofReal.comp hχc).integrable_of_hasCompactSupport (hasCompactSupport_rungeBumpC hρ0)
  have e : ∫ y, (χ y : ℂ) * fbWave k 0 y =
      ((∫ y, χ y : ℝ) : ℂ) + ∫ y, (χ y : ℂ) * (fbWave k 0 y - 1) := by
    rw [← integral_complex_ofReal, ← integral_add i2 i1]
    congr 1; funext y; ring
  have hbound : ‖∫ y, (χ y : ℂ) * (fbWave k 0 y - 1)‖ ≤ (1 / 2) * ∫ y, χ y := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hχc.integrable_of_hasCompactSupport hχs).const_mul (1 / 2))
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rungeBump_nonneg ρ1 y)]
    by_cases hy : ‖y‖ < ρ1
    · have : ‖fbWave k 0 y - 1‖ ≤ 1 / 2 := by
        have := hball (x := y) (by rw [dist_zero_right]; exact hy.trans_le hρ1.2)
        rw [dist_eq_norm, fbWave_zero_zero] at this
        exact this.le
      nlinarith [rungeBump_nonneg ρ1 y]
    · simp [χ, rungeBump_eq_zero hρ0 (not_lt.1 hy)]
  rw [hzero] at e
  have : ‖((∫ y, χ y : ℝ) : ℂ)‖ ≤ (1 / 2) * ∫ y, χ y := by
    rw [show ((∫ y, χ y : ℝ) : ℂ) = -∫ y, (χ y : ℂ) * (fbWave k 0 y - 1) by
      linear_combination -e, norm_neg]
    exact hbound
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hIpos] at this
  linarith
