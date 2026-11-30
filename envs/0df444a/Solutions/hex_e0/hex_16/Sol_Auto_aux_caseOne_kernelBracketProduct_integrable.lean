-- Prove2me | solution 1 for Auto.aux_caseOne_kernelBracketProduct_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:31.416294+00:00
-- url     : https://prove2.me/submissions/1ce03e9b-d011-419e-bf52-434b66a84b0b

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_fd.hex_1d.Thm_Auto_aux_caseOne_scaledBracketBumpReal_product_integrable
public import Theorems.hex_4b.hex_8b.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq
public import Theorems.hex_d8.hex_fe.Thm_Auto_aux_integrable_scaledBracketBumpReal


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    (q : SequencePair × Fin 2) (j : ℤ) (w₁ : ℝ)
    (hq₀ : SpacedSequence (q.1 0)) (hq₁ : SpacedSequence (q.1 1)) :
    Integrable (fun p : ℝ => aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) := by
  let t₀ : ℝ := q.1 0 j
  let t₁ : ℝ := q.1 1 j
  have ht₀ : 0 < t₀ := by simpa [t₀] using (hq₀ j).1
  have ht₁ : 0 < t₁ := by simpa [t₁] using (hq₁ j).1
  by_cases hu : q.2 = 0
  · have hprod := aux_caseOne_scaledBracketBumpReal_product_integrable
      2 2 t₀ t₁ (-w₁) w₁ (by norm_num) (by norm_num) ht₀ ht₁
    convert hprod using 1
    funext p
    simp [aux_kernelBracketProduct, W, hu, t₀, t₁,
      ← aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
  · have hu' : q.2 = 1 := by
      exact Fin.eq_one_of_ne_zero q.2 hu
    have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have hbase : Integrable (fun x : ℝ => scaledBracketBumpReal 2 t₀ x) :=
      aux_integrable_scaledBracketBumpReal 2 t₀ (by norm_num) ht₀
    have hscaled : Integrable (fun p : ℝ =>
        scaledBracketBumpReal 2 t₀ (-Real.sqrt 2 * p)) := by
      convert hbase.comp_mul_left' (neg_ne_zero.mpr (ne_of_gt hsqrt)) using 1
    have hconst : Integrable (fun p : ℝ =>
        scaledBracketBumpReal 2 t₀ (-Real.sqrt 2 * p) *
          scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁)) := by
      simpa [mul_comm] using hscaled.mul_const
        (scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁))
    convert hconst using 1
    funext p
    have hsquare : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := by norm_num
    have hfirst : (W q.2 (-w₁ - p, w₁ - p)).1 = -Real.sqrt 2 * p := by
      rw [hu']
      simp only [W, Fin.isValue]
      apply (div_eq_iff (ne_of_gt hsqrt)).2
      calc
        (-w₁ - p) + (w₁ - p) = -2 * p := by ring
        _ = -(Real.sqrt 2)^2 * p := by rw [hsquare]
        _ = (-Real.sqrt 2 * p) * Real.sqrt 2 := by ring
    have hsecond : (W q.2 (-w₁ - p, w₁ - p)).2 = Real.sqrt 2 * w₁ := by
      rw [hu']
      simp only [W, Fin.isValue]
      apply (div_eq_iff (ne_of_gt hsqrt)).2
      calc
        -(-w₁ - p) + (w₁ - p) = 2 * w₁ := by ring
        _ = (Real.sqrt 2)^2 * w₁ := by rw [hsquare]
        _ = (Real.sqrt 2 * w₁) * Real.sqrt 2 := by ring
    simp [aux_kernelBracketProduct, t₀, t₁, hfirst, hsecond,
      ← aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
end Auto
