-- Prove2me | Theorems.hex_41.hex_a8.Thm_Kyprianou_Ch10_LampertiRepair_deterministic_unkilled_levy_concatenation
-- name    : Kyprianou.Ch10.LampertiRepair.deterministic_unkilled_levy_concatenation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:32:06.141174+00:00
-- url     : https://prove2.me/theorems/41a8bc2b-52f1-5388-93de-f1f81990b3ed
-- title:
--   Independent whole Lévy increments can replace the future at a deterministic time
-- statement:
--   The independent past and future laws factor. The same measurable joining map recovers the original path and the independent continuation.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.deterministic_unkilled_levy_concatenation {D F : Type*} [MeasurableSpace D] [MeasurableSpace F]
    (P : Measure D) (Q : Measure F) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℝ≥0 → D → ℝ) (Z : ℝ≥0 → F → ℝ) (a : ℝ≥0)
    (hX : ∀ t, Measurable (X t)) (hZ : ∀ t, Measurable (Z t))
    (hI : IndepFun (fun w t => X (min t a) w)
      (fun w t => X (a+t) w - X a w) P)
    (hFuture : P.map (fun w t => X (a+t) w - X a w) = Q.map (fun w t => Z t w)) :
    (P.prod Q).map (fun p (t : ℝ≥0) =>
      if t < a then X t p.1 else X a p.1 + Z (t-a) p.2) = P.map (fun w t => X t w) := by sorry
