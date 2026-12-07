-- Prove2me | Theorems.hex_2a.hex_3e.Thm_Kyprianou_Ch10_LampertiRepair_affine_reflected_driver_exact_full_future
-- name    : Kyprianou.Ch10.LampertiRepair.affine_reflected_driver_exact_full_future
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:22:08.403486+00:00
-- url     : https://prove2.me/theorems/2a3e3afc-a022-5355-b0f7-62d00e705b70
-- title:
--   Whole future increments of the reflected driver
-- statement:
--   Reflect and shift actual paths, obtaining the same future-increment law from the zero start.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.affine_reflected_driver_exact_full_future {D : Type} [MeasurableSpace D] (P : Measure D)
    [IsProbabilityMeasure P] (X : Time → D → ℝ) (hX : ∀ t, Measurable (X t))
    (hInd : ∀ a : Time, IndepFun (fun w t => X (min t a) w)
      (fun w t => X (a+t) w - X a w) P)
    (hFuture : ∀ a : Time, P.map (fun w t => X (a+t) w - X a w) = P.map (fun w t => X t w))
    (R : Levy.PositiveJumpPaths (ℝ × D))
    (hRL : ∀ x, R.law x = (Measure.dirac x).prod P)
    (hRX : ∀ t w, R.path t w = w.1 - X t w.2) :
    ∀ x a, IndepFun (fun w t => R.path (min t a) w)
      (fun w t => R.path (a+t) w - R.path a w) (R.law x) ∧
      (R.law x).map (fun w t => R.path (a+t) w - R.path a w) =
        (R.law 0).map (fun w t => R.path t w) := by
  sorry
