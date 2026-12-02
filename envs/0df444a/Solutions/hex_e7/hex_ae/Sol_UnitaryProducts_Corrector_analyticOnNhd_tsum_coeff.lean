-- Prove2me | solution 1 for UnitaryProducts.Corrector.analyticOnNhd_tsum_coeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:23:38.093053+00:00
-- url     : https://prove2.me/submissions/805f262d-a6b8-45d2-af04-a482d53cd582

module
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Definitions.hex_f7.hex_a4.Def_UnitaryProducts_Corrector_SeriesIdentity
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Real
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
namespace UnitaryProducts.Corrector
theorem _root_.solution {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n : ℕ ↦ ‖c n‖ * r ^ n)) :
    AnalyticOnNhd ℂ (fun a : A ↦ ∑' n : ℕ, c n • a ^ n) (Metric.ball 0 R) := by
  have hrad : ENNReal.ofReal R ≤ (FormalMultilinearSeries.ofScalars A c).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hrR : (r : ℝ) < R := by simpa using (ENNReal.lt_ofReal_iff_toReal_lt (by simp)).mp hr
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      (hsum r r.coe_nonneg hrR)
    rw [FormalMultilinearSeries.ofScalars_norm]
  have hball : HasFPowerSeriesOnBall (fun a : A ↦ ∑' n : ℕ, c n • a ^ n)
      (FormalMultilinearSeries.ofScalars A c) 0 (ENNReal.ofReal R) := by
    refine ⟨hrad, by simpa using hR, fun {y} hy ↦ ?_⟩
    simpa only [zero_add, FormalMultilinearSeries.sum,
      FormalMultilinearSeries.ofScalars_apply_eq] using
      (FormalMultilinearSeries.ofScalars A c).hasSum (Metric.eball_subset_eball hrad hy)
  simpa only [Metric.eball_ofReal] using hball.analyticOnNhd
end UnitaryProducts.Corrector
