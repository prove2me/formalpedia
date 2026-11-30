-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_scaledBracketBumpReal_product_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:24:18.51578+00:00
-- url     : https://prove2.me/submissions/66db50c9-f456-4e8a-a4da-d8e0bd8c6049

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_36.hex_b4.Thm_Auto_aux_integrable_scaledBracketBumpReal_translate
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_57.hex_69.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_two_le_inv

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (sigma r x : ℝ)
    (hsigma : 0 < sigma) (hr : 0 < r) :
    Integrable (fun y : ℝ =>
      scaledBracketBumpReal 2 sigma (x - y) * scaledBracketBumpReal 2 r y) := by
  have hbase : Integrable (fun y : ℝ => scaledBracketBumpReal 2 sigma (x - y)) :=
    aux_integrable_scaledBracketBumpReal_translate 2 sigma x (by norm_num) hsigma
  refine (hbase.const_mul r⁻¹).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have hleftBase : Continuous (fun y : ℝ => 1 + |sigma⁻¹ * (x - y)|) := by fun_prop
    have hrightBase : Continuous (fun y : ℝ => 1 + |r⁻¹ * y|) := by fun_prop
    have hleft : Continuous (fun y : ℝ => scaledBracketBumpReal 2 sigma (x - y)) := by
      unfold scaledBracketBumpReal
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro y
      exact hleftBase.continuousAt.rpow_const (Or.inl (by positivity))
    have hright : Continuous (fun y : ℝ => scaledBracketBumpReal 2 r y) := by
      unfold scaledBracketBumpReal
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro y
      exact hrightBase.continuousAt.rpow_const (Or.inl (by positivity))
    exact hleft.mul hright
  · filter_upwards [] with y
    have hleft : 0 ≤ scaledBracketBumpReal 2 sigma (x - y) :=
      aux_scaledBracketBumpReal_nonneg _ _ _ hsigma
    have hright : 0 ≤ scaledBracketBumpReal 2 r y :=
      aux_scaledBracketBumpReal_nonneg _ _ _ hr
    have hle := aux_diagonalSquareRoot_scaledBracketBumpReal_two_le_inv r y hr
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hleft hright)]
    calc
      scaledBracketBumpReal 2 sigma (x - y) * scaledBracketBumpReal 2 r y ≤
          scaledBracketBumpReal 2 sigma (x - y) * r⁻¹ :=
        mul_le_mul_of_nonneg_left hle hleft
      _ = r⁻¹ * scaledBracketBumpReal 2 sigma (x - y) := by ring
end Auto
