-- Prove2me | solution 1 for Auto.aux_caseOne_scaledBracketBumpReal_product_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:56:57.266135+00:00
-- url     : https://prove2.me/submissions/1b495f7a-129d-49b2-8bba-6d4ece1a48c4

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_d8.hex_5c.Thm_Auto_aux_caseOne_scaledBracketBumpReal_le_inv
public import Theorems.hex_36.hex_b4.Thm_Auto_aux_integrable_scaledBracketBumpReal_translate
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
    (n₀ n₁ s₀ s₁ x₀ x₁ : ℝ) (hn₀ : 1 < n₀) (hn₁ : 0 ≤ n₁)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) :
    Integrable (fun p : ℝ => scaledBracketBumpReal n₀ s₀ (x₀ - p) *
      scaledBracketBumpReal n₁ s₁ (x₁ - p)) := by
  have hbase : Integrable (fun p : ℝ => scaledBracketBumpReal n₀ s₀ (x₀ - p)) :=
    aux_integrable_scaledBracketBumpReal_translate n₀ s₀ x₀ hn₀ hs₀
  refine (hbase.const_mul s₁⁻¹).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have hleftBase : Continuous (fun p : ℝ => 1 + |s₀⁻¹ * (x₀ - p)|) := by fun_prop
    have hrightBase : Continuous (fun p : ℝ => 1 + |s₁⁻¹ * (x₁ - p)|) := by fun_prop
    have hleft : Continuous (fun p : ℝ => scaledBracketBumpReal n₀ s₀ (x₀ - p)) := by
      unfold scaledBracketBumpReal
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro p
      exact hleftBase.continuousAt.rpow_const (Or.inl (by positivity))
    have hright : Continuous (fun p : ℝ => scaledBracketBumpReal n₁ s₁ (x₁ - p)) := by
      unfold scaledBracketBumpReal
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro p
      exact hrightBase.continuousAt.rpow_const (Or.inl (by positivity))
    exact hleft.mul hright
  · filter_upwards [] with p
    have hleft : 0 ≤ scaledBracketBumpReal n₀ s₀ (x₀ - p) :=
      aux_scaledBracketBumpReal_nonneg _ _ _ hs₀
    have hright : 0 ≤ scaledBracketBumpReal n₁ s₁ (x₁ - p) :=
      aux_scaledBracketBumpReal_nonneg _ _ _ hs₁
    have hle := aux_caseOne_scaledBracketBumpReal_le_inv n₁ s₁ (x₁ - p) hn₁ hs₁
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hleft hright)]
    calc
      scaledBracketBumpReal n₀ s₀ (x₀ - p) *
          scaledBracketBumpReal n₁ s₁ (x₁ - p) ≤
        scaledBracketBumpReal n₀ s₀ (x₀ - p) * s₁⁻¹ :=
          mul_le_mul_of_nonneg_left hle hleft
      _ = s₁⁻¹ * scaledBracketBumpReal n₀ s₀ (x₀ - p) := by ring
end Auto
