-- Prove2me | solution 1 for Noba2021.Bridges.largeJumpCutoffFirstMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:20:40.932925+00:00
-- url     : https://prove2.me/submissions/b17ffa35-8358-4387-98b3-96e2c2097538

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (hν : IsLevyMeasure ν)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} ν)
    (η : ℝ) (hη : 0<η) :
    IntegrableOn (fun z : ℝ => z) {z : ℝ | η≤|z|} ν := by
  let A := {z : ℝ | η≤|z|}
  let B := {z : ℝ | |z|<1}
  have hm : MeasurableSet B := measurableSet_lt measurable_abs measurable_const
  have hA : MeasurableSet A := measurableSet_le measurable_const measurable_abs
  letI : IsFiniteMeasure (ν.restrict (A∩B)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono inter_subset_left).trans_lt (hν.measure_setOf_abs_ge_lt_top hη)⟩
  have h₁ : IntegrableOn (fun z : ℝ => z) (A∩B) ν := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem (hA.inter hm)] with z hz
    rw [Real.norm_eq_abs]
    exact (show |z|<1 from hz.2).le
  have h₂ : IntegrableOn (fun z : ℝ => z) (A∩Bᶜ) ν := by
    refine (hBig.mono_set (fun z hz => show 1 ≤ |z| from le_of_not_gt (show ¬ |z| < 1 from hz.2))).mono'
      measurable_id.aestronglyMeasurable (Eventually.of_forall (fun z => by rw [Real.norm_eq_abs]))
  have hU : A=(A∩B) ∪ (A∩Bᶜ) := by
    ext z; simp [and_or_left]
  change IntegrableOn (fun z : ℝ => z) A ν
  rw [hU]
  exact h₁.union h₂
