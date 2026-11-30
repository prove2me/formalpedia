-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Fourier.scratch_caseTwo_u0_occurrence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:27:16.282211+00:00
-- url     : https://prove2.me/submissions/6770e91a-24fd-4698-bd05-61d66eafa619

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_6a.hex_cb.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_caseTwo_orthogonal_split
public import Theorems.hex_41.hex_e8.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_caseTwo_u0_threeBump_raw
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier
namespace Auto.aux_caseTwo.ScratchCase2Fourier
theorem _root_.solution (v₀ v₁ lam t₀ t₁ : ℝ)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    (∫ p : ℝ, scaledBracketBump 2 lam p *
      ((t₀⁻¹ + t₁⁻¹) *
        (scaledBracketBump 2 t₀ (v₀ - p) * scaledBracketBump 2 t₁ (v₁ - p)))) ≤
      9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * (t₀⁻¹ + t₁⁻¹) *
        (scaledBracketBump 2 t₀ v₀ * scaledBracketBump 2 (max lam t₁) v₁ +
          scaledBracketBump 2 lam v₀ * scaledBracketBump 2 (max t₀ t₁) v₁ +
          scaledBracketBump 2 lam ((v₀ + v₁) / Real.sqrt 2) *
            scaledBracketBump 2 (max t₀ t₁) ((v₀ - v₁) / Real.sqrt 2)) := by
  let A : ℝ := scaledBracketBump 2 t₀ v₀ * scaledBracketBump 2 (max lam t₁) v₁
  let B : ℝ := scaledBracketBump 2 lam v₀ * scaledBracketBump 2 (max t₀ t₁) v₁
  let C : ℝ := scaledBracketBump 2 lam ((v₀ + v₁) / Real.sqrt 2) *
    scaledBracketBump 2 (max t₀ t₁) ((v₀ - v₁) / Real.sqrt 2)
  let Braw : ℝ := scaledBracketBump 2 lam v₀ *
    scaledBracketBump 2 (max t₀ t₁) (v₀ - v₁)
  let κ : ℝ := t₀⁻¹ + t₁⁻¹
  have hκ : 0 ≤ κ := by
    dsimp [κ]
    exact add_nonneg (inv_nonneg.mpr ht₀.le) (inv_nonneg.mpr ht₁.le)
  have hD : 0 ≤ C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 := by
    norm_num [C_bumpTriangle, C_bumpTriangleTilde, C_twoBumpEstimate,
      Real.rpow_natCast]
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (aux_scaledBracketBump_nonneg 2 ht₀ _)
      (aux_scaledBracketBump_nonneg 2 (lt_max_of_lt_right ht₁) _)
  have hraw := scratch_caseTwo_u0_threeBump_raw v₀ v₁ lam t₀ t₁ hlam ht₀ ht₁
  have hraw' :
      (∫ p : ℝ, scaledBracketBump 2 lam p *
        scaledBracketBump 2 t₀ (v₀ - p) * scaledBracketBump 2 t₁ (v₁ - p)) ≤
        C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * (A + Braw) := by
    simpa [A, Braw] using hraw
  have hsplit := scratch_caseTwo_orthogonal_split v₀ v₁ lam (max t₀ t₁)
    hlam (lt_max_of_lt_left ht₀)
  have hsplit' : Braw ≤ 9 * (B + C) := by
    simpa [Braw, B, C] using hsplit
  have hsum : A + Braw ≤ 9 * (A + B + C) := by
    calc
      A + Braw = Braw + A := by ring
      _ ≤ 9 * (B + C) + A := by
        simpa [add_comm] using add_le_add_right hsplit' A
      _ = A + 9 * (B + C) := by ring
      _ ≤ 9 * (A + B + C) := by nlinarith [hA]
  have htriple :
      (∫ p : ℝ, scaledBracketBump 2 lam p *
        scaledBracketBump 2 t₀ (v₀ - p) * scaledBracketBump 2 t₁ (v₁ - p)) ≤
        9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * (A + B + C) := by
    calc
      (∫ p : ℝ, scaledBracketBump 2 lam p *
          scaledBracketBump 2 t₀ (v₀ - p) * scaledBracketBump 2 t₁ (v₁ - p)) ≤
          C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * (A + Braw) := hraw'
      _ ≤ C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
          (9 * (A + B + C)) :=
        mul_le_mul_of_nonneg_left hsum hD
      _ = 9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * (A + B + C) := by
        ring
  change (∫ p : ℝ, scaledBracketBump 2 lam p *
      (κ * (scaledBracketBump 2 t₀ (v₀ - p) * scaledBracketBump 2 t₁ (v₁ - p)))) ≤
      9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * κ * (A + B + C)
  calc
    (∫ p : ℝ, scaledBracketBump 2 lam p *
        (κ * (scaledBracketBump 2 t₀ (v₀ - p) * scaledBracketBump 2 t₁ (v₁ - p)))) =
        κ * (∫ p : ℝ, scaledBracketBump 2 lam p *
          scaledBracketBump 2 t₀ (v₀ - p) * scaledBracketBump 2 t₁ (v₁ - p)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with p
      ring
    _ ≤ κ *
        (9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * (A + B + C)) :=
      mul_le_mul_of_nonneg_left htriple hκ
    _ = 9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * κ * (A + B + C) := by
      ring
end Auto.aux_caseTwo.ScratchCase2Fourier
