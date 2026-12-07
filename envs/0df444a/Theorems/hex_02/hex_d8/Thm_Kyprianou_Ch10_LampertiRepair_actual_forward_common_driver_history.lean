-- Prove2me | Theorems.hex_02.hex_d8.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_common_driver_history
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_common_driver_history
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:20:42.244818+00:00
-- url     : https://prove2.me/theorems/02d81e02-fc77-5d95-b437-e945c846fa63
-- title:
--   Common original forward driver history
-- statement:
--   Real-time natural history contains the original Lévy path and the independent killing observations.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_common_driver_history {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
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
      Martingale (fun (t : Time) w => Real.exp (-((t : ℝ)*Mechanism.psi T q)) * L t w) F.rightCont (X.law x) ∧
      IsStoppingTime F.rightCont (Levy.firstStrictNegative X.path) ∧
      IsStoppingTime F.rightCont kill ∧
      ∀ u : Mass, IsStoppingTime F.rightCont (fun w => Clock.inverse (Clock.reciprocal X.path w) u) := by
  sorry
