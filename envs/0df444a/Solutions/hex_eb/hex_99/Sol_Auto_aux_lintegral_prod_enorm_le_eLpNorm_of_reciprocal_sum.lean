-- Prove2me | solution 1 for Auto.aux_lintegral_prod_enorm_le_eLpNorm_of_reciprocal_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:10:15.837758+00:00
-- url     : https://prove2.me/submissions/7d1dd05d-8b31-4d41-9987-72d40c9ab35b

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] (μ : Measure α)
    (f : ι → α → ℝ) (hf : ∀ i, AEMeasurable (f i) μ) (p : ι → ℕ)
    (hp : ∀ i, p i ≠ 0) (hsum : ∑ i, ((p i : ℝ)⁻¹) = 1) :
    ∫⁻ x, ∏ i, ‖f i x‖ₑ ∂μ ≤ ∏ i, eLpNorm (f i) (p i : ℝ≥0∞) μ := by
  have hpR (i : ι) : (p i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp i)
  have hholder :
      ∫⁻ x, ∏ i, (‖f i x‖ₑ ^ (p i : ℝ)) ^ ((p i : ℝ)⁻¹) ∂μ ≤
        ∏ i, (∫⁻ x, ‖f i x‖ₑ ^ (p i : ℝ) ∂μ) ^ ((p i : ℝ)⁻¹) := by
    simpa using ENNReal.lintegral_prod_norm_pow_le (ι := ι) (μ := μ) Finset.univ
      (f := fun i x => ‖f i x‖ₑ ^ (p i : ℝ))
      (fun i _ => ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
        (measurable_enorm.comp_aemeasurable (hf i)))
      (p := fun i => (p i : ℝ)⁻¹) hsum
      (fun i _ => inv_nonneg.mpr (by positivity))
  have hnorm (i : ι) :
      (∫⁻ x, ‖f i x‖ₑ ^ (p i : ℝ) ∂μ) ^ ((p i : ℝ)⁻¹) =
        eLpNorm (f i) (p i : ℝ≥0∞) μ := by
    symm
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal]
    · simp
    · exact_mod_cast hp i
    · exact ENNReal.coe_ne_top
  calc
    (∫⁻ x, ∏ i, ‖f i x‖ₑ ∂μ) =
        ∫⁻ x, ∏ i, (‖f i x‖ₑ ^ (p i : ℝ)) ^ ((p i : ℝ)⁻¹) ∂μ := by
          apply lintegral_congr
          intro x
          apply Finset.prod_congr rfl
          intro i _
          symm
          rw [← ENNReal.rpow_mul,
            mul_inv_cancel₀ (hpR i), ENNReal.rpow_one]
    _ ≤ ∏ i, (∫⁻ x, ‖f i x‖ₑ ^ (p i : ℝ) ∂μ) ^ ((p i : ℝ)⁻¹) := hholder
    _ = ∏ i, eLpNorm (f i) (p i : ℝ≥0∞) μ := by
      apply Finset.prod_congr rfl
      intro i _
      exact hnorm i
end Auto
