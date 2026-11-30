-- Prove2me | solution 1 for Auto.aux_caseOne_u0_real_integrand_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:03.311037+00:00
-- url     : https://prove2.me/submissions/d590deee-7602-4c0d-82f8-a7df9edc6622

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_d8.hex_5c.Thm_Auto_aux_caseOne_scaledBracketBumpReal_le_inv
public import Theorems.hex_fd.hex_1d.Thm_Auto_aux_caseOne_scaledBracketBumpReal_product_integrable
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    (w0 w1 lambda t0 t1 : ℝ) (hlambda : 0 < lambda)
    (ht0 : 0 < t0) (ht1 : 0 < t1) :
    Integrable (fun p : ℝ =>
      min 1 (lambda⁻¹ * |p|) *
        (scaledBracketBumpReal 2 lambda w0 +
          scaledBracketBumpReal 2 lambda (w0 + p)) *
        scaledBracketBumpReal 2 t0 (-w1 - p) *
        scaledBracketBumpReal 2 t1 (w1 - p)) := by
  let T : ℝ → ℝ := fun p =>
    scaledBracketBumpReal 2 t0 (-w1 - p) *
      scaledBracketBumpReal 2 t1 (w1 - p)
  let f : ℝ → ℝ := fun p =>
    min 1 (lambda⁻¹ * |p|) *
      (scaledBracketBumpReal 2 lambda w0 +
        scaledBracketBumpReal 2 lambda (w0 + p)) *
      scaledBracketBumpReal 2 t0 (-w1 - p) *
      scaledBracketBumpReal 2 t1 (w1 - p)
  let g : ℝ → ℝ := fun p => 2 * lambda⁻¹ * T p
  change Integrable f
  have hT : Integrable T := by
    have hbase := aux_caseOne_scaledBracketBumpReal_product_integrable
      2 2 t0 t1 (-w1) w1 (by norm_num) (by norm_num) ht0 ht1
    simpa [T] using hbase
  have hmajor : Integrable g := by
    simpa [g] using hT.const_mul (2 * lambda⁻¹)
  refine hmajor.mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have hmin : Continuous (fun p : ℝ => min 1 (lambda⁻¹ * |p|)) := by fun_prop
    have hlambdaBase : Continuous (fun p : ℝ => 1 + |lambda⁻¹ * (w0 + p)|) := by
      fun_prop
    have ht0Base : Continuous (fun p : ℝ => 1 + |t0⁻¹ * (-w1 - p)|) := by
      fun_prop
    have ht1Base : Continuous (fun p : ℝ => 1 + |t1⁻¹ * (w1 - p)|) := by
      fun_prop
    have hsum : Continuous (fun p : ℝ =>
        scaledBracketBumpReal 2 lambda w0 +
          scaledBracketBumpReal 2 lambda (w0 + p)) := by
      have hconst : Continuous (fun _ : ℝ => scaledBracketBumpReal 2 lambda w0) :=
        continuous_const
      have hvar : Continuous (fun p : ℝ => scaledBracketBumpReal 2 lambda (w0 + p)) := by
        unfold scaledBracketBumpReal
        apply continuous_const.mul
        rw [continuous_iff_continuousAt]
        intro p
        exact hlambdaBase.continuousAt.rpow_const (Or.inl (by positivity))
      exact hconst.add hvar
    have hT0 : Continuous (fun p : ℝ => scaledBracketBumpReal 2 t0 (-w1 - p)) := by
      unfold scaledBracketBumpReal
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro p
      exact ht0Base.continuousAt.rpow_const (Or.inl (by positivity))
    have hT1 : Continuous (fun p : ℝ => scaledBracketBumpReal 2 t1 (w1 - p)) := by
      unfold scaledBracketBumpReal
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro p
      exact ht1Base.continuousAt.rpow_const (Or.inl (by positivity))
    dsimp [f]
    convert (hmin.mul hsum).mul (hT0.mul hT1) using 1
    ext p
    change min 1 (lambda⁻¹ * |p|) *
        (scaledBracketBumpReal 2 lambda w0 + scaledBracketBumpReal 2 lambda (w0 + p)) *
        scaledBracketBumpReal 2 t0 (-w1 - p) *
        scaledBracketBumpReal 2 t1 (w1 - p) =
      (min 1 (lambda⁻¹ * |p|) *
        (scaledBracketBumpReal 2 lambda w0 + scaledBracketBumpReal 2 lambda (w0 + p))) *
        (scaledBracketBumpReal 2 t0 (-w1 - p) *
          scaledBracketBumpReal 2 t1 (w1 - p))
    ring
  · filter_upwards [] with p
    have hTnon : 0 ≤ T p := by
      dsimp [T]
      exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ ht0)
        (aux_scaledBracketBumpReal_nonneg _ _ _ ht1)
    have hminnon : 0 ≤ min 1 (lambda⁻¹ * |p|) :=
      le_min (by norm_num) (mul_nonneg (inv_nonneg.mpr hlambda.le) (abs_nonneg _))
    have hsumNonneg : 0 ≤ scaledBracketBumpReal 2 lambda w0 +
        scaledBracketBumpReal 2 lambda (w0 + p) :=
      add_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hlambda)
        (aux_scaledBracketBumpReal_nonneg _ _ _ hlambda)
    have hsumle : scaledBracketBumpReal 2 lambda w0 +
        scaledBracketBumpReal 2 lambda (w0 + p) ≤ 2 * lambda⁻¹ := by
      calc
        scaledBracketBumpReal 2 lambda w0 + scaledBracketBumpReal 2 lambda (w0 + p) ≤
            lambda⁻¹ + lambda⁻¹ :=
          add_le_add
            (aux_caseOne_scaledBracketBumpReal_le_inv 2 lambda w0 (by norm_num) hlambda)
            (aux_caseOne_scaledBracketBumpReal_le_inv 2 lambda (w0 + p) (by norm_num) hlambda)
        _ = 2 * lambda⁻¹ := by ring
    have hminsum : min 1 (lambda⁻¹ * |p|) *
        (scaledBracketBumpReal 2 lambda w0 +
          scaledBracketBumpReal 2 lambda (w0 + p)) ≤ 2 * lambda⁻¹ := by
      calc
        min 1 (lambda⁻¹ * |p|) *
            (scaledBracketBumpReal 2 lambda w0 +
              scaledBracketBumpReal 2 lambda (w0 + p)) ≤
            1 * (scaledBracketBumpReal 2 lambda w0 +
              scaledBracketBumpReal 2 lambda (w0 + p)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hsumNonneg
        _ = scaledBracketBumpReal 2 lambda w0 +
              scaledBracketBumpReal 2 lambda (w0 + p) := by ring
        _ ≤ 2 * lambda⁻¹ := hsumle
    have hfnon : 0 ≤ f p := by
      dsimp [f]
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg hminnon hsumNonneg)
          (aux_scaledBracketBumpReal_nonneg _ _ _ ht0))
        (aux_scaledBracketBumpReal_nonneg _ _ _ ht1)
    have hgnon : 0 ≤ g p := by
      dsimp [g]
      exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hlambda.le)) hTnon
    have hfg : f p ≤ g p := by
      dsimp [f, g, T]
      calc
        min 1 (lambda⁻¹ * |p|) *
            (scaledBracketBumpReal 2 lambda w0 +
              scaledBracketBumpReal 2 lambda (w0 + p)) *
            scaledBracketBumpReal 2 t0 (-w1 - p) *
            scaledBracketBumpReal 2 t1 (w1 - p) =
            (min 1 (lambda⁻¹ * |p|) *
              (scaledBracketBumpReal 2 lambda w0 +
                scaledBracketBumpReal 2 lambda (w0 + p))) *
              (scaledBracketBumpReal 2 t0 (-w1 - p) *
                scaledBracketBumpReal 2 t1 (w1 - p)) := by ring
        _ ≤ (2 * lambda⁻¹) *
              (scaledBracketBumpReal 2 t0 (-w1 - p) *
                scaledBracketBumpReal 2 t1 (w1 - p)) :=
          mul_le_mul_of_nonneg_right hminsum hTnon
    simpa only [Real.norm_eq_abs, abs_of_nonneg hfnon, abs_of_nonneg hgnon] using hfg
end Auto
