-- Prove2me | solution 1 for Besicovitch.annulus_inter_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:18:44.77219+00:00
-- url     : https://prove2.me/submissions/1539f439-7881-4088-8fa2-de34cc18b92f

module
public import Definitions.hex_94.hex_ab.Def_Besicovitch_Rectifiability_BadConvexThickening
public import Definitions.hex_21.hex_59.Def_Besicovitch_Measure_StraightDifferentiation
public import Definitions.hex_85.hex_22.Def_Besicovitch_Rectifiability_DensityPoint
public import Theorems.hex_39.hex_81.Thm_Besicovitch_IsStraightMeasure_measure_closedBall_le


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
namespace Besicovitch
theorem _root_.solution {mu : Measure X} [IsFiniteMeasure mu]
    (hmu : IsStraightMeasure mu) {F : Set X}
    {z : X} {sigma alpha rho : ℝ}
    (hsigma : 0 < sigma) (halpha_pos : 0 < alpha) (halpha : alpha < 28) (hrho : 0 < rho)
    (hball : ENNReal.ofReal (2 * sigma * rho) < mu (Metric.ball z rho))
    (hloss : mu (Metric.ball z rho \ F) < ENNReal.ofReal (sigma * alpha / 28 * rho)) :
    ((Metric.ball z rho \ Metric.ball z (sigma * rho / 2)) ∩ F).Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have hsubset : Metric.ball z rho ⊆
      (Metric.ball z rho \ F) ∪ Metric.ball z (sigma * rho / 2) := by
    intro x hx
    by_cases hxF : x ∈ F
    · by_cases hxinner : x ∈ Metric.ball z (sigma * rho / 2)
      · exact Or.inr hxinner
      · have : x ∈ (Metric.ball z rho \ Metric.ball z (sigma * rho / 2)) ∩ F :=
          ⟨⟨hx, hxinner⟩, hxF⟩
        rw [hempty] at this
        exact this.elim
    · exact Or.inl ⟨hx, hxF⟩
  have hinner : mu (Metric.ball z (sigma * rho / 2)) ≤ ENNReal.ofReal (sigma * rho) := by
    calc
      mu (Metric.ball z (sigma * rho / 2)) ≤
          mu (Metric.closedBall z (sigma * rho / 2)) :=
        measure_mono Metric.ball_subset_closedBall
      _ ≤ ENNReal.ofReal (2 * (sigma * rho / 2)) :=
        hmu.measure_closedBall_le z (sigma * rho / 2)
      _ = ENNReal.ofReal (sigma * rho) := by ring_nf
  have hupper : mu (Metric.ball z rho) < ENNReal.ofReal (2 * sigma * rho) := by
    calc
      mu (Metric.ball z rho) ≤
          mu (Metric.ball z rho \ F) + mu (Metric.ball z (sigma * rho / 2)) :=
        (measure_mono hsubset).trans (measure_union_le _ _)
      _ < ENNReal.ofReal (sigma * alpha / 28 * rho) +
          ENNReal.ofReal (sigma * rho) :=
        ENNReal.add_lt_add_of_lt_of_le (measure_ne_top mu _) hloss hinner
      _ = ENNReal.ofReal (sigma * alpha / 28 * rho + sigma * rho) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      _ < ENNReal.ofReal (2 * sigma * rho) := by
        apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
        have halpha' : alpha / 28 < 1 := (div_lt_one (by norm_num)).2 halpha
        nlinarith [mul_lt_mul_of_pos_left halpha' (mul_pos hsigma hrho)]
  exact (not_lt_of_ge hball.le) hupper
end Besicovitch
