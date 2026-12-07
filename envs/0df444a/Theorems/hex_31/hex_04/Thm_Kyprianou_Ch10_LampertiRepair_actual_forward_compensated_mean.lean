-- Prove2me | Theorems.hex_31.hex_04.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_compensated_mean
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_compensated_mean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T18:21:57.474756+00:00
-- url     : https://prove2.me/theorems/310477da-d7b3-5ddb-b23c-ea7753364173
-- title:
--   The actual Lamperti compensation preserves its expectation
-- statement:
--   Use the capped stopped martingale and controlled terminal limit without dividing by the killed state.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_compensated_mean {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (hY : ∀ w, Measurable (fun t : Time => lampertiForward X kill w t))
    (x u q : Time) (hx : 0 < (x : ℝ)) (hq : 0 < (q : ℝ))
    (hExp : Killing.HasExponentialKilling (X.law x) kill T.killing) :
    let F (z : Mass) := z.toReal * (expNegMass q z).toReal
    (∫ w, (expNegMass q (lampertiForward X kill w u)).toReal - Mechanism.psi T q *
      (∫ s in Ioc (0 : ℝ) (u : ℝ), F (lampertiForward X kill w (Real.toNNReal s))) ∂X.law x)
      = Real.exp (-((q : ℝ)*(x : ℝ))) := by
  sorry
