-- Prove2me | solution 1 for Besicovitch.weightedPairScore_le_smul_second_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:54:04.953941+00:00
-- url     : https://prove2.me/submissions/b22e0edd-01f8-4d2b-87e7-840014c367dd

module
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Mathlib.Topology.Order.IntermediateValue
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
section
@[expose] public section
noncomputable section
open Set
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem norm_eq_norm_smul_add_norm_sub_smul {q : E} {a : ℝ}
    (ha_zero : 0 ≤ a) (ha_one : a ≤ 1) :
    ‖q‖ = ‖a • q‖ + ‖q - a • q‖ := by
  have h_one_sub : 0 ≤ 1 - a := sub_nonneg.mpr ha_one
  have hq : q - a • q = (1 - a) • q := by module
  rw [hq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ha_zero, abs_of_nonneg h_one_sub]
  ring
private theorem norm_replace_by_smul_le (x q : E) {a : ℝ}
    (ha_zero : 0 ≤ a) (ha_one : a ≤ 1) :
    ‖x - q‖ ≤ ‖x - a • q‖ + (‖q‖ - ‖a • q‖) := by
  have h := norm_le_norm_add_norm_sub' (x - q) (x - a • q)
  have hdiff : (x - q) - (x - a • q) = -(q - a • q) := by abel
  rw [hdiff, norm_neg] at h
  have hnorm := norm_eq_norm_smul_add_norm_sub_smul (q := q) ha_zero ha_one
  linarith
end Besicovitch
end
end
end

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Besicovitch
theorem _root_.solution (e : E) (c lambda mu : ℝ)
    (p₁ p₂ w₁ w₂ : E) {a : ℝ} (ha_zero : 0 ≤ a) (ha_one : a ≤ 1)
    (hmu : 0 ≤ mu) (hpenalty : 2 + mu ≤ weightedSecondPenalty c lambda mu) :
    weightedPairScore e c lambda mu p₁ p₂ w₁ w₂ ≤
      weightedPairScore e c lambda mu p₁ (a • p₂) w₁ w₂ := by
  have hnorm := norm_eq_norm_smul_add_norm_sub_smul (q := p₂) ha_zero ha_one
  have hdifference : 0 ≤ ‖p₂‖ - ‖a • p₂‖ := by
    rw [hnorm]
    simp
  have hfirst := norm_replace_by_smul_le (e - w₂) p₂ ha_zero ha_one
  have hsecond := norm_replace_by_smul_le (e - w₁) p₂ ha_zero ha_one
  have hsecond' :
      mu / 2 * ‖e - w₁ - p₂‖ ≤
        mu / 2 * ‖e - w₁ - a • p₂‖ + mu / 2 * (‖p₂‖ - ‖a • p₂‖) := by
    calc
      _ ≤ mu / 2 * (‖e - w₁ - a • p₂‖ +
          (‖p₂‖ - ‖a • p₂‖)) :=
        mul_le_mul_of_nonneg_left hsecond (div_nonneg hmu (by norm_num))
      _ = _ := by ring
  have hmargin := mul_nonneg (sub_nonneg.mpr hpenalty) hdifference
  simp only [weightedPairScore, weightedFirstPenalty, weightedSecondPenalty,
    weightedConstantTerm]
  dsimp only [weightedSecondPenalty] at hmargin
  rw [show e - p₂ - w₂ = (e - w₂) - p₂ by abel,
    show e - a • p₂ - w₂ = (e - w₂) - a • p₂ by abel,
    show e - w₁ - p₂ = (e - w₁) - p₂ by abel,
    show e - w₁ - a • p₂ = (e - w₁) - a • p₂ by abel]
  nlinarith
end Besicovitch
