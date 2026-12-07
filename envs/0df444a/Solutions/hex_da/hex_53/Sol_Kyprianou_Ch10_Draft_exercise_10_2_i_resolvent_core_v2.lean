-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.exercise_10_2_i_resolvent_core_v2
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T08:56:01.288517+00:00
-- url     : https://prove2.me/submissions/1f84f969-9646-4fbd-893b-1e2d59d93b4b

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_87.hex_dd.Thm_Kyprianou_Ch10_Exercise102Repair_conditioned_discount_at_product_clock
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)
-- CARD-PREAMBLE-END

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω),
      Levy.HasLevyLaw X →
      Measurable (fun p : Time × Ω => X.path p.1 p.2) →
      ∀ (x : Time) (q : ℝ), 0 < x → 0 < q →
      ∀ (C : Conditioning.CandidateLaw Ω) (f : ℝ → Mass),
        IsLevyConditioning X x C →
        Measurable f →
        let S : Set (Ω × ℝ) :=
          {p | (Real.toNNReal p.2 : Mass) < Levy.firstStrictNegative X.path p.1}
        let g : Ω × ℝ → Mass := fun p =>
          ENNReal.ofReal (X.path (Real.toNNReal p.2) p.1 / (x : ℝ)) *
            f (X.path (Real.toNNReal p.2) p.1)
        (∫⁻ p, S.indicator g p ∂ (X.law (x : ℝ)).prod (ProbabilityTheory.expMeasure q)) =
        ∫⁻ t in Set.Ici (0 : ℝ),
          (ENNReal.ofReal q * ENNReal.ofReal (Real.exp (-(q * t)))) *
            (∫⁻ w, f (X.path (Real.toNNReal t) w) ∂ C.tilted) ∂
              (volume : Measure ℝ) := by
  intro Ω m X hX hJ x q hx hq C f hC hf
  exact Kyprianou.Ch10.Exercise102Repair.conditioned_discount_at_product_clock
    X hX hJ x q hq C hC f hf
