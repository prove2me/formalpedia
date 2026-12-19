-- Prove2me | solution 1 for CVQKD.Energy.integral_symmetricCross_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:19.801627+00:00
-- url     : https://prove2.me/submissions/2749da87-dd4d-4fd9-a744-ff0416ff42ed

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Theorems.hex_0e.hex_63.Thm_CVQKD_Energy_scalar_geometricMean_bound
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

section
/-! A Hermitian cross-term estimate from positive real polarization. It uses
the established positive-decomposition trace norm, with no non-Hermitian norm
or purification assumption. The scalar optimization includes zero masses. -/

set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory
namespace CVQKD.Energy
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator ContinuousLinearMap
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private theorem sandwichMap_add_sub_sum (T : HermitianTC H) (A B : H →L[ℂ] G) :
    sandwichMap (A + B) T + sandwichMap (A - B) T =
      (2 : ℝ) • (sandwichMap A T + sandwichMap B T) := by
  apply operator_injective
  simp only [map_add, map_sub, map_smul, sandwichMap_operator, sandwich,
    add_comp, sub_comp, comp_add, comp_sub]
  module

private theorem sandwichMap_real_smul (T : HermitianTC H) (A : H →L[ℂ] G) (t : ℝ) :
    sandwichMap (t • A) T = (t * t) • sandwichMap A T := by
  apply operator_injective
  have ha : (t • A).adjoint = t • A.adjoint := by
    change ((t : ℂ) • A).adjoint = (t : ℂ) • A.adjoint
    rw [map_smulₛₗ]
    simp
  simp only [sandwichMap_operator, map_smul, sandwich, ha, smul_comp, comp_smul, smul_smul]

/-- A positive linear map can be applied before the polarization bound.
There is no trace-preservation or contraction hypothesis on this map. -/
private theorem positiveMap_symmetricCross_norm_le (Φ : HermitianTC H →ₗ[ℝ] HermitianTC G)
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    {T : HermitianTC H} (hT : Positive T) (A B : H →L[ℂ] H) :
    ‖Φ (symmetricCross T A B)‖ ≤
      realTrace (Φ (sandwichMap A T)) + realTrace (Φ (sandwichMap B T)) := by
  have hp := hΦ _ (sandwichMap_positive (A + B) hT)
  have hm := hΦ _ (sandwichMap_positive (A - B) hT)
  have h := traceNorm_le_decomposition
    (hp.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (hm.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (by simp only [symmetricCross, map_smul, map_sub, smul_sub] :
      Φ (symmetricCross T A B) =
        (1 / 2 : ℝ) • Φ (sandwichMap (A + B) T) -
          (1 / 2 : ℝ) • Φ (sandwichMap (A - B) T))
  have he := congrArg (fun S => realTrace (Φ S)) (sandwichMap_add_sub_sum T A B)
  simp only [map_add, map_smul, smul_eq_mul] at he h
  change ‖Φ (symmetricCross T A B)‖ ≤ _ at h
  linarith

/-- The adjustable bound used under the scalar integral. -/
private theorem positiveMap_symmetricCross_norm_le_scaled
    (Φ : HermitianTC H →ₗ[ℝ] HermitianTC G)
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    {T : HermitianTC H} (hT : Positive T) (A B : H →L[ℂ] H)
    {t : ℝ} (ht : 0 < t) :
    ‖Φ (symmetricCross T A B)‖ ≤
      t * realTrace (Φ (sandwichMap A T)) +
        t⁻¹ * realTrace (Φ (sandwichMap B T)) := by
  have h := positiveMap_symmetricCross_norm_le Φ hΦ hT (t • A) B
  have hc : symmetricCross T (t • A) B = t • symmetricCross T A B := by
    change symmetricCrossBilin T (t • A) B = t • symmetricCrossBilin T A B
    simp only [map_smul, LinearMap.smul_apply]
  rw [hc, map_smul, norm_smul, Real.norm_of_nonneg ht.le,
    sandwichMap_real_smul, map_smul, map_smul] at h
  simp only [smul_eq_mul] at h
  apply (mul_le_mul_iff_right₀ ht).mp
  simpa only [mul_add, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] using h
end CVQKD.Energy
end

/-! A Hermitian cross-term estimate from positive real polarization. It uses
the established positive-decomposition trace norm, with no non-Hermitian norm
or purification assumption. The scalar optimization includes zero masses. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.Energy
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator ContinuousLinearMap
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem solution
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Φ : X → HermitianTC H →ₗ[ℝ] HermitianTC G)
    (hΦ : ∀ x T, Positive T → Positive (Φ x T))
    {T : HermitianTC H} (hT : Positive T) (A B : H →L[ℂ] H)
    (hiA : Integrable (fun x => realTrace (Φ x (sandwichMap A T))) μ)
    (hiB : Integrable (fun x => realTrace (Φ x (sandwichMap B T))) μ)
    (hiH : Integrable (fun x => ‖Φ x (symmetricCross T A B)‖) μ) :
    (∫ x, ‖Φ x (symmetricCross T A B)‖ ∂μ) ≤
      2 * Real.sqrt ((∫ x, realTrace (Φ x (sandwichMap A T)) ∂μ) *
        (∫ x, realTrace (Φ x (sandwichMap B T)) ∂μ)) := by
  apply scalar_geometricMean_bound
    (integral_nonneg (fun x => (hΦ x _ (sandwichMap_positive A hT)).trace_nonneg))
    (integral_nonneg (fun x => (hΦ x _ (sandwichMap_positive B hT)).trace_nonneg))
  intro t ht
  calc
    _ ≤ ∫ x, (t * realTrace (Φ x (sandwichMap A T)) +
        t⁻¹ * realTrace (Φ x (sandwichMap B T))) ∂μ :=
      integral_mono hiH ((hiA.const_mul t).add (hiB.const_mul t⁻¹))
        (fun x => positiveMap_symmetricCross_norm_le_scaled (Φ x) (hΦ x) hT A B ht)
    _ = _ := by rw [integral_add (hiA.const_mul t) (hiB.const_mul t⁻¹),
      integral_const_mul, integral_const_mul]
