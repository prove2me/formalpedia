-- Prove2me | solution 1 for Besicovitch.IsStraightMeasure.ae_exists_scale_measure_closedBall_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:19:14.325041+00:00
-- url     : https://prove2.me/submissions/b4f10182-94ef-44e3-b988-a31cc10f879a

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_21.hex_59.Def_Besicovitch_Measure_StraightDifferentiation
public import Theorems.hex_ae.hex_f1.Thm_Besicovitch_IsStraightMeasure_measure_le_of_ball_cover

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable [SecondCountableTopology X]
variable [BorelSpace X]
namespace Besicovitch
namespace IsStraightMeasure
theorem _root_.solution
    {mu nu : Measure X} [IsFiniteMeasure nu]
    (hmu : IsStraightMeasure mu) (hsingular : nu ⟂ₘ mu) {k : ℝ} (hk : 0 < k) :
    ∀ᵐ x ∂mu, ∃ scale : ℝ, 0 < scale ∧ ∀ r : ℝ, 0 < r → r < scale →
      nu (Metric.closedBall x r) < ENNReal.ofReal (k * r) := by
  obtain ⟨A, hA, hnuA, hmuAc⟩ := hsingular
  let bad : Set X := {x | x ∈ A ∧ ∀ scale : ℝ, 0 < scale →
    ∃ r : ℝ, 0 < r ∧ r < scale ∧ ENNReal.ofReal (k * r) ≤ nu (Metric.closedBall x r)}
  have hbad : mu bad = 0 := by
    apply le_antisymm ?_ bot_le
    apply ENNReal.le_of_forall_pos_le_add
    intro epsilon hepsilon _
    let c := ENNReal.ofReal (10 / k)
    have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < 10 / k)).ne'
    have hctop : c ≠ ∞ := ENNReal.ofReal_ne_top
    have htol : 0 < (epsilon : ℝ≥0∞) / c :=
      ENNReal.div_pos (by exact_mod_cast hepsilon.ne') hctop
    obtain ⟨U, hAU, hU, hnuU⟩ := A.exists_isOpen_lt_of_lt (μ := nu) _ (hnuA ▸ htol)
    have hcover : ∀ x ∈ bad, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
        Metric.closedBall x r ⊆ U ∧
          ENNReal.ofReal (k * r) ≤ nu (Metric.closedBall x r) := by
      intro x hx
      obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hAU hx.1))
      obtain ⟨r, hr, hrsmall, hrmass⟩ := hx.2 (min 1 delta) (lt_min zero_lt_one hdelta)
      refine ⟨r, hr, (hrsmall.trans_le (min_le_left _ _)).le, ?_, hrmass⟩
      exact (Metric.closedBall_subset_ball (hrsmall.trans_le (min_le_right _ _))).trans hball
    have hbound := hmu.measure_le_of_ball_cover hk hcover
    calc
      mu bad ≤ c * nu U := hbound
      _ ≤ c * ((epsilon : ℝ≥0∞) / c) := by gcongr
      _ = 0 + (epsilon : ℝ≥0∞) := by
        rw [ENNReal.mul_div_cancel hc0 hctop, zero_add]
  have haebad : ∀ᵐ x ∂mu, x ∉ bad := by
    simpa only [ae_iff, not_not, setOf_mem_eq] using hbad
  have haeA : ∀ᵐ x ∂mu, x ∈ A := by
    rwa [ae_iff]
  filter_upwards [haebad, haeA] with x hx hxA
  by_contra hnot
  push Not at hnot
  exact hx ⟨hxA, hnot⟩
end IsStraightMeasure
end Besicovitch
