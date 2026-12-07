-- Prove2me | Theorems.hex_27.hex_8e.Thm_Kyprianou_Ch10_LampertiRepair_actual_restored_path_joint_law
-- name    : Kyprianou.Ch10.LampertiRepair.actual_restored_path_joint_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:51:43.427587+00:00
-- url     : https://prove2.me/theorems/278e945e-fabe-5b38-a9ae-9f4055db8f62
-- title:
--   The genuine restored raw path retains its joint law with independent killing
-- statement:
--   At the observed cut use the genuine left seam and attach a fresh stationary future, preserving both raw data and lifetime.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_restored_path_joint_law {D F : Type} [MeasurableSpace D] [MeasurableSpace F]
    (P : Measure D) (Q : Measure F) (E : Measure Mass)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure E]
    (X : Time → D → ℝ) (Z : Time × F → ℝ)
    (hX : ∀ t, Measurable (X t)) (hZ : Measurable Z)
    (hZero : ∀ᵐ c ∂E, c ≠ 0)
    (L : (Time → ℝ × ℝ) → Mass) (hLm : Measurable L)
    (hRay : ∀ (p : Time → ℝ × ℝ) (l : Mass),
      (∀ t : Time, (p t).2 ≠ 0 ↔ l ≤ (t : Mass)) → L p = l)
    (seam : (Time → ℝ × ℝ) → ℝ) (hSeam : Measurable seam)
    (hSeamExact : ∀ (f : Time → ℝ) (s : Time) (v : ℝ), 0 < s →
      Tendsto f (𝓝[<] s) (𝓝 v) →
      let p (t : Time) : ℝ × ℝ := if t < s then (f t,0) else (0,1)
      L p = (s : Mass) → seam p = v)
    (hNoJump : ∀ a : Time, 0 < a → ∀ᵐ w ∂P,
      Tendsto (fun t => X t w) (𝓝[<] a) (𝓝 (X a w)))
    (hPast : ∀ a : Time, IndepFun (fun w t => X (min t a) w)
      (fun w t => X (a+t) w - X a w) P)
    (hFuture : ∀ a : Time, P.map (fun w t => X (a+t) w - X a w) =
      Q.map (fun w t => Z (t,w))) :
    let V (p : D × Mass) (t : Time) : ℝ × ℝ :=
      if (t : Mass) < p.2 then (X t p.1,0) else (0,1)
    let restore (u : (Time → ℝ × ℝ) × F) (t : Time) : ℝ :=
      if (t : Mass) < L u.1 then (u.1 t).1 else
        seam u.1 + Z (t - (L u.1).toNNReal,u.2)
    (E.prod (P.prod Q)).map (fun p => (L (V (p.2.1,p.1)),restore (V (p.2.1,p.1),p.2.2))) =
      E.prod (P.map (fun w t => X t w)) := by
  sorry
