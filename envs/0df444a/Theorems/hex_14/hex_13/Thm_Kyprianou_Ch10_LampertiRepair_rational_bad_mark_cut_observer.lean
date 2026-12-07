-- Prove2me | Theorems.hex_14.hex_13.Thm_Kyprianou_Ch10_LampertiRepair_rational_bad_mark_cut_observer
-- name    : Kyprianou.Ch10.LampertiRepair.rational_bad_mark_cut_observer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:51:10.4966+00:00
-- url     : https://prove2.me/theorems/1413fd18-e39c-5892-a719-521e36a7d582
-- title:
--   A rational path observer measurably stops at the first strict bad mark
-- statement:
--   Use rational samples of the cemetery and strict negative set; right-side approaches recover the exact cut including time zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.rational_bad_mark_cut_observer :
    let bad : Set (ℝ × ℝ) := {v | v.2 ≠ 0 ∨ v.1 < 0}
    let r (q : ℚ) : ℝ≥0 := Real.toNNReal q
    let read (p : ℝ≥0 → ℝ × ℝ) : ℝ≥0∞ :=
      ⨅ q : ℚ, if p (r q) ∈ bad then (r q : ℝ≥0∞) else ⊤
    Measurable read ∧
      (∀ p : ℝ≥0 → ℝ × ℝ,
        (∀ (t : ℝ≥0) (a : ℝ≥0∞), p t ∈ bad → (t : ℝ≥0∞) < a →
          ∃ q : ℚ, (r q : ℝ≥0∞) < a ∧ p (r q) ∈ bad) →
        read p = sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ p t.toNNReal ∈ bad}) ∧
      (∀ t : ℝ≥0,
        Measurable (fun p : ℝ≥0 → ℝ × ℝ =>
          if (t : ℝ≥0∞) < read p then p t else (0,1))) := by sorry
