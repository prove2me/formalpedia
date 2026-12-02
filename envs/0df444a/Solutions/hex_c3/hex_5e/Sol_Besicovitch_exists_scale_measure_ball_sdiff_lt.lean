-- Prove2me | solution 1 for Besicovitch.exists_scale_measure_ball_sdiff_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:23:03.221366+00:00
-- url     : https://prove2.me/submissions/2dedea77-a3c1-469b-9782-1da2b93a4f9a

module
public import Definitions.hex_94.hex_ab.Def_Besicovitch_Rectifiability_BadConvexThickening
public import Definitions.hex_21.hex_59.Def_Besicovitch_Measure_StraightDifferentiation
public import Definitions.hex_85.hex_22.Def_Besicovitch_Rectifiability_DensityPoint
public import Theorems.hex_39.hex_81.Thm_Besicovitch_IsStraightMeasure_measure_closedBall_le
public import Theorems.hex_f8.hex_6d.Thm_Besicovitch_mem_badConvexSets
attribute [local simp] Besicovitch.mem_badConvexSets



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
namespace Besicovitch
theorem _root_.solution
    {mu : Measure X} [IsFiniteMeasure mu]
    (hmu : IsStraightMeasure mu) {F : Set X}
    {z : X}
    (hdensity : Tendsto
      (fun r ↦ mu (Fᶜ ∩ Metric.closedBall z r) / mu (Metric.closedBall z r))
      (𝓝[>] 0) (𝓝 0)) {k : ℝ} (hk : 0 < k) :
    ∃ scale : ℝ, 0 < scale ∧ ∀ r : ℝ, 0 < r → r < scale →
      mu (Metric.ball z r \ F) < ENNReal.ofReal (k * r) := by
  have hepsilon : 0 < ENNReal.ofReal (k / 2) := ENNReal.ofReal_pos.2 (by positivity)
  have heventually : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      mu (Fᶜ ∩ Metric.closedBall z r) / mu (Metric.closedBall z r) <
        ENNReal.ofReal (k / 2) :=
    hdensity.eventually (Iio_mem_nhds hepsilon)
  obtain ⟨neighborhood, hneighborhood, hsubset⟩ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp heventually
  obtain ⟨scale, hscale, hball⟩ := Metric.mem_nhds_iff.mp hneighborhood
  refine ⟨scale, hscale, fun r hr hrscale ↦ ?_⟩
  have hr_mem : r ∈ neighborhood ∩ Ioi (0 : ℝ) := by
    refine ⟨hball ?_, hr⟩
    simpa [Real.dist_eq, abs_of_pos hr] using hrscale
  have hratio := hsubset hr_mem
  have hset : Metric.ball z r \ F ⊆ Fᶜ ∩ Metric.closedBall z r := by
    intro x hx
    exact ⟨hx.2, Metric.ball_subset_closedBall hx.1⟩
  by_cases hball_zero : mu (Metric.closedBall z r) = 0
  · have houtside_zero : mu (Metric.ball z r \ F) = 0 :=
      measure_mono_null hset (measure_mono_null inter_subset_right hball_zero)
    rw [houtside_zero]
    exact ENNReal.ofReal_pos.2 (mul_pos hk hr)
  · have hnumerator : mu (Fᶜ ∩ Metric.closedBall z r) <
        ENNReal.ofReal (k / 2) * mu (Metric.closedBall z r) := by
      exact (ENNReal.div_lt_iff (Or.inl hball_zero)
        (Or.inl (measure_ne_top mu _))).mp hratio
    calc
      mu (Metric.ball z r \ F) ≤ mu (Fᶜ ∩ Metric.closedBall z r) := measure_mono hset
      _ < ENNReal.ofReal (k / 2) * mu (Metric.closedBall z r) := hnumerator
      _ ≤ ENNReal.ofReal (k / 2) * ENNReal.ofReal (2 * r) := by
        gcongr
        exact hmu.measure_closedBall_le z r
      _ = ENNReal.ofReal (k * r) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ k / 2)]
        congr 1
        ring
end Besicovitch
