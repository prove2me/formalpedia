-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiMeas.lampertiForward_coordinate_measurable
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T20:02:27.808912+00:00
-- url     : https://prove2.me/submissions/bf8ba9a5-1681-47bd-add4-f7eb54eaf72e

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_ca.hex_79.Thm_Kyprianou_Ch10_LampertiMeas_inverse_clock_measurable
import Theorems.hex_a3.hex_35.Thm_Kyprianou_Ch10_LampertiMeas_random_time_evaluation_measurable
import Theorems.hex_cc.hex_09.Thm_Kyprianou_Ch10_Bridges_actualFirstStrictNegativeMeasurable
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 4000000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- Each coordinate of the forward Lamperti transform is measurable, given a
measurable killing time: the inverse clock is measurable, the first strict
negative passage is measurable, and evaluation at the inverse clock is
measurable. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (kill : Ω → Mass)
    (hX : Levy.HasLevyLaw X) (hk : Measurable kill) (t : Time) :
    Measurable (fun ω => lampertiForward X kill ω t) := by
  classical
  have hθ : Measurable (fun ω =>
      Clock.inverse (Clock.reciprocal X.path ω) (t : Mass)) :=
    Kyprianou.Ch10.LampertiMeas.inverse_clock_measurable X hX (t : Mass)
  have hτ : Measurable (Levy.firstStrictNegative X.path) :=
    Kyprianou.Ch10.Bridges.actualFirstStrictNegativeMeasurable X hX
  have hEval : Measurable (fun ω => ENNReal.ofReal
      (X.path (Clock.inverse (Clock.reciprocal X.path ω) (t : Mass)).toNNReal ω)) :=
    Kyprianou.Ch10.LampertiMeas.random_time_evaluation_measurable X hX _ hθ
  have hS1 : MeasurableSet {ω | kill ω ≠ ⊤ ∧ kill ω ≤
      Clock.inverse (Clock.reciprocal X.path ω) (t : Mass)} := by
    have h1 : MeasurableSet {ω | kill ω ≤
        Clock.inverse (Clock.reciprocal X.path ω) (t : Mass)} :=
      measurableSet_le hk hθ
    have h2 : MeasurableSet {ω | kill ω ≠ ⊤} :=
      (hk (measurableSet_singleton ⊤)).compl
    rw [Set.setOf_and]
    exact h2.inter h1
  have hS2 : MeasurableSet {ω | Levy.firstStrictNegative X.path ω ≠ ⊤ ∧
      Levy.firstStrictNegative X.path ω ≤
      Clock.inverse (Clock.reciprocal X.path ω) (t : Mass)} := by
    have h1 : MeasurableSet {ω | Levy.firstStrictNegative X.path ω ≤
        Clock.inverse (Clock.reciprocal X.path ω) (t : Mass)} :=
      measurableSet_le hτ hθ
    have h2 : MeasurableSet {ω | Levy.firstStrictNegative X.path ω ≠ ⊤} :=
      (hτ (measurableSet_singleton ⊤)).compl
    rw [Set.setOf_and]
    exact h2.inter h1
  have hS3 : MeasurableSet {ω |
      Clock.inverse (Clock.reciprocal X.path ω) (t : Mass) = ⊤} :=
    hθ (measurableSet_singleton ⊤)
  have hfun : (fun ω => lampertiForward X kill ω t) =
      {ω | kill ω ≠ ⊤ ∧ kill ω ≤
        Clock.inverse (Clock.reciprocal X.path ω) (t : Mass)}.piecewise
        (fun _ => ⊤)
        ({ω | Levy.firstStrictNegative X.path ω ≠ ⊤ ∧
          Levy.firstStrictNegative X.path ω ≤
          Clock.inverse (Clock.reciprocal X.path ω) (t : Mass)}.piecewise
          (fun _ => 0)
          ({ω | Clock.inverse (Clock.reciprocal X.path ω) (t : Mass) = ⊤}.piecewise
            (fun _ => ⊤)
            (fun ω => ENNReal.ofReal
              (X.path (Clock.inverse (Clock.reciprocal X.path ω) (t : Mass)).toNNReal ω)))) := by
    funext ω
    by_cases h1 : kill ω ≠ ⊤ ∧ kill ω ≤
        Clock.inverse (Clock.reciprocal X.path ω) (t : Mass)
    · simp [Set.piecewise, h1, lampertiForward, h1.1, h1.2]
    · by_cases h2 : Levy.firstStrictNegative X.path ω ≠ ⊤ ∧
          Levy.firstStrictNegative X.path ω ≤
          Clock.inverse (Clock.reciprocal X.path ω) (t : Mass)
      · simp [Set.piecewise, h1, h2, lampertiForward]
      · by_cases h3 : Clock.inverse (Clock.reciprocal X.path ω) (t : Mass) = ⊤
        · simp [Set.piecewise, h1, h2, h3, lampertiForward]
        · simp [Set.piecewise, h1, h2, h3, lampertiForward]
  rw [hfun]
  exact Measurable.piecewise hS1 measurable_const
    (Measurable.piecewise hS2 measurable_const
      (Measurable.piecewise hS3 measurable_const hEval))
