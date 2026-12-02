-- Prove2me | solution 1 for Besicovitch.uniformDensitySet_ball_measure_gt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:11:47.395259+00:00
-- url     : https://prove2.me/submissions/85dbef38-bb0b-447c-8b2e-fde047a5a99f

module
public import Definitions.hex_14.hex_41.Def_Besicovitch_Measure_DensityBasic
public import Mathlib.MeasureTheory.Measure.Prod
public import Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
namespace Besicovitch
theorem _root_.solution {mu : Measure X}
    {A : Set X} {β γ : ℝ}
    {m : ℕ} {x : X} (hβ : 0 ≤ β) (hβγ : β < γ)
    (hx : x ∈ uniformDensitySet mu A γ m) {r : ℝ} (hr : 0 < r)
    (hr_small : r < 1 / (m + 1 : ℝ)) :
    ENNReal.ofReal (2 * β * r) < mu (Metric.ball x r) := by
  have hγ : 0 < γ := hβ.trans_lt hβγ
  have hratio : β / γ < 1 := (div_lt_one hγ).2 hβγ
  have hlower : β / γ * r < r := by
    nlinarith [mul_lt_mul_of_pos_right hratio hr]
  obtain ⟨q : ℚ, hq_lower, hq_upper⟩ := exists_rat_btwn hlower
  have hq_pos : 0 < (q : ℝ) := by
    have hratio_nonneg : 0 ≤ β / γ := div_nonneg hβ hγ.le
    nlinarith [mul_nonneg hratio_nonneg hr.le]
  have hq_small : (q : ℝ) < 1 / (m + 1 : ℝ) := hq_upper.trans hr_small
  have hreal : 2 * β * r < 2 * γ * (q : ℝ) := by
    have hscaled := mul_lt_mul_of_pos_left hq_lower hγ
    field_simp at hscaled
    nlinarith
  have hofReal : ENNReal.ofReal (2 * β * r) <
      ENNReal.ofReal (2 * γ * (q : ℝ)) := by
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 hreal
  exact hofReal.trans_le <| (hx.2 q hq_pos hq_small).trans <|
    measure_mono (Metric.ball_subset_ball hq_upper.le)
end Besicovitch
