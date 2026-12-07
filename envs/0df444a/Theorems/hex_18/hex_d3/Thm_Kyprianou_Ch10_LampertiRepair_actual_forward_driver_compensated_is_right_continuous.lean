-- Prove2me | Theorems.hex_18.hex_d3.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_driver_compensated_is_right_continuous
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_driver_compensated_is_right_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:20:32.614605+00:00
-- url     : https://prove2.me/theorems/18d39245-cbd4-56d7-a492-5ed3747694c6
-- title:
--   Right continuity of the actual compensated forward driver
-- statement:
--   The killed driver path is right continuous and the compensator is continuous, in the original filtration.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_driver_compensated_is_right_continuous {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (x : ℝ) (hExp : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (q : Time) :
    let V (t : Time) (w : Ω) : ℝ × ℝ :=
      (X.path t w, if (t : Mass) < kill w then (0 : ℝ) else 1)
    let L (t : Time) (w : Ω) : ℝ :=
      if (t : Mass) < kill w then Real.exp (-((q : ℝ)*X.path t w)) else 0
    ∃ F : Filtration Time m,
      (∀ s, F s = MeasurableSpace.comap
        (fun w (r : {a : Time // a ≤ s}) => V r.1 w) inferInstance) ∧
      (∀ t, Integrable (L t) (X.law x)) ∧
      Martingale (fun (t : Time) w => L t w - Mechanism.psi T q *
        (∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r) w)) F.rightCont (X.law x) ∧
      (∀ᵐ w ∂X.law x, ∀ t : Time, ContinuousWithinAt
        (fun s : Time => L s w - Mechanism.psi T q *
          (∫ r in Ioc (0 : ℝ) (s : ℝ), L (Real.toNNReal r) w)) (Ici t) t) ∧
      IsStoppingTime F.rightCont (Levy.firstStrictNegative X.path) ∧
      IsStoppingTime F.rightCont kill ∧
      ∀ u : Mass, IsStoppingTime F.rightCont (fun w => Clock.inverse (Clock.reciprocal X.path w) u) := by
  sorry
