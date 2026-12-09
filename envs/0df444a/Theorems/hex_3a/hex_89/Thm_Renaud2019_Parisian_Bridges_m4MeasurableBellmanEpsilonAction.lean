-- Prove2me | Theorems.hex_3a.hex_89.Thm_Renaud2019_Parisian_Bridges_m4MeasurableBellmanEpsilonAction
-- name    : Renaud2019.Parisian.Bridges.m4MeasurableBellmanEpsilonAction
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:25:02.795866+00:00
-- url     : https://prove2.me/theorems/3a89e5b8-4b1a-5380-9dd9-80d94e4fa503
-- title:
--   Measurable nearly optimal rational payment
-- statement:
--   Enumerate the rational actions and select the first funded action within epsilon of the value.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.ENNReal.Operations
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false

/-- Countable feasible actions with a finite pointwise Bellman bound have
a measurable ε-maximiser. No continuity of the action or state space is
needed. -/

theorem Renaud2019.Parisian.Bridges.m4MeasurableBellmanEpsilonAction {E : Type*} [MeasurableSpace E]
    (F : ℕ → E → ℝ≥0∞) (K : ℕ → E → Prop)
    (hF : ∀ i, Measurable (F i)) (hK : ∀ i, MeasurableSet {z | K i z})
    (h0 : ∀ z, ∃ i, K i z) (ε : ℝ≥0∞) (hε : 0 < ε) (hε' : ε ≠ ⊤)
    (hV : ∀ z, (⨆ i : ℕ, if K i z then F i z else 0) ≠ ⊤) :
    ∃ a : E → ℕ, Measurable a ∧ ∀ z, K (a z) z ∧
      (⨆ i : ℕ, if K i z then F i z else 0) ≤ F (a z) z + ε := by sorry
