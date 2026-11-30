-- Prove2me | solution 1 for SheetDecomposition.sum_sheets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:55:51.047456+00:00
-- url     : https://prove2.me/submissions/00952e78-b7ae-4e3d-926d-534640a4a550

import Mathlib
import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_87.hex_dc.Def_Development_WeilBound_CoreStatements_VolumeEquality_ContDiffAtBallPot
import Theorems.hex_15.hex_65.Thm_SheetDecomposition_hasSum_sheets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open MeasureTheory Filter Topology Matrix GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ENNReal ComplexOrder
namespace SheetDecomposition
theorem _root_.solution {X : Type*} [MeasurableSpace X] (μ : Measure X) {np : ℕ}
    (FF : Fin np → Set X) (pc : ℕ → Fin np) (B : ℕ → Set X) (d : Fin np → ℕ)
    (hF : ∀ k, MeasurableSet (FF k)) (hBm : ∀ m, MeasurableSet (B m))
    (hB : ∀ m, B m ⊆ FF (pc m)) (f : Fin np → X → ℝ)
    (hc : ∀ k, ∀ᵐ t ∂μ, t ∈ FF k → {m | pc m = k ∧ t ∈ B m}.encard = d k)
    (hf : ∀ k, IntegrableOn (f k) (FF k) μ) :
    Summable (fun m => ∫ t in B m, |f (pc m) t| ∂μ) ∧
      ∑' m, ∫ t in B m, f (pc m) t ∂μ = ∑ k, (d k : ℝ) * ∫ t in FF k, f k t ∂μ := by
  classical
  set F : ℕ → X → ℝ := fun m => (B m).indicator (f (pc m)) with hFdef
  have hFint : ∀ m, Integrable (F m) μ := fun m =>
    ((hf (pc m)).mono_set (hB m)).integrable_indicator (hBm m)
  have hInt : ∀ m, ∫ t in B m, f (pc m) t ∂μ = ∫ t, F m t ∂μ := fun m =>
    (integral_indicator (hBm m)).symm
  have hIntAbs : ∀ m, ∫ t in B m, |f (pc m) t| ∂μ = (∫⁻ t, ‖F m t‖ₑ ∂μ).toReal := by
    intro m
    rw [← integral_norm_eq_lintegral_enorm (hFint m).aestronglyMeasurable, ← integral_indicator (hBm m)]
    congr 1
    funext t
    simp only [F, Set.indicator_apply]
    split_ifs <;> simp [Real.norm_eq_abs]
  have hae : ∀ᵐ t ∂μ, ∀ k, t ∈ FF k → {m | pc m = k ∧ t ∈ B m}.encard = d k := ae_all_iff.mpr hc
  have hmeas : ∀ k, AEMeasurable (fun t => (d k : ℝ≥0∞) * (FF k).indicator (fun x => ‖f k x‖ₑ) t) μ := by
    intro k
    apply AEMeasurable.const_mul
    exact (aemeasurable_indicator_iff (hF k)).mpr (hf k).aestronglyMeasurable.enorm
  have hlin : ∑' m, ∫⁻ t, ‖F m t‖ₑ ∂μ = ∑ k, (d k : ℝ≥0∞) * ∫⁻ t in FF k, ‖f k t‖ₑ ∂μ := by
    rw [← lintegral_tsum (fun m => (hFint m).aestronglyMeasurable.enorm)]
    have hae1 : ∀ᵐ t ∂μ, ∑' m, ‖F m t‖ₑ =
        ∑ k, (d k : ℝ≥0∞) * (FF k).indicator (fun x => ‖f k x‖ₑ) t := by
      filter_upwards [hae] with t ht
      have h := hasSum_sheets FF pc B d hB (fun k x => ‖f k x‖ₑ) t ht
      simp only [nsmul_eq_mul] at h
      rw [← h.tsum_eq]
      congr 1
      funext m
      simp only [F, Set.indicator_apply]
      split_ifs <;> simp
    rw [lintegral_congr_ae hae1, lintegral_finset_sum' _ (fun k _ => hmeas k)]
    apply Finset.sum_congr rfl
    intro k _
    rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), lintegral_indicator (hF k)]
  have hne : ∑' m, ∫⁻ t, ‖F m t‖ₑ ∂μ ≠ ⊤ := by
    rw [hlin]
    exact (ENNReal.sum_lt_top.mpr fun k _ =>
      ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (hf k).hasFiniteIntegral).ne
  constructor
  · simp_rw [hIntAbs]
    exact ENNReal.summable_toReal hne
  · simp_rw [hInt]
    rw [← integral_tsum (fun m => (hFint m).aestronglyMeasurable) hne]
    have hae2 : ∀ᵐ t ∂μ, ∑' m, F m t = ∑ k, (d k : ℝ) * (FF k).indicator (f k) t := by
      filter_upwards [hae] with t ht
      have h := (hasSum_sheets FF pc B d hB f t ht).tsum_eq
      simpa only [nsmul_eq_mul] using h
    rw [integral_congr_ae hae2,
      integral_finset_sum _ (fun k _ => ((hf k).integrable_indicator (hF k)).const_mul _)]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul, integral_indicator (hF k)]
end SheetDecomposition
