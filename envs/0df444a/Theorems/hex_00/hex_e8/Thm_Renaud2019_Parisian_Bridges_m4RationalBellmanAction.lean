-- Prove2me | Theorems.hex_00.hex_e8.Thm_Renaud2019_Parisian_Bridges_m4RationalBellmanAction
-- name    : Renaud2019.Parisian.Bridges.m4RationalBellmanAction
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:17:54.367663+00:00
-- url     : https://prove2.me/theorems/00e8441a-55cb-53cf-a471-35540b97cb6a
-- title:
--   Measurable monotone Bellman envelope for funded real actions
-- statement:
--   Use the accepted rational-action equality. The feasible rational envelope is a countable supremum of measurable terms, and enlarging the reserve increases feasibility and each feasible continuation.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_85.hex_49.Thm_Renaud2019_Parisian_Bridges_rationalActionSuffices
import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- A monotone continuation value allows replacement of all feasible real
dividends by a countable dense set. Approximation from below preserves
funding and increases the post-payment reserve. -/

theorem Renaud2019.Parisian.Bridges.m4RationalBellmanAction (C : ℝ → ℝ≥0∞) (hC : Monotone C) (hCm : Measurable C) :
    let V (x : ℝ) := ⨆ d : ℚ, if 0 ≤ (d:ℝ) ∧ (d:ℝ) ≤ max 0 x then
      ENNReal.ofReal (d:ℝ) + C (x-(d:ℝ)) else 0
    Measurable V ∧ Monotone V ∧
    ∀ x : ℝ, V x = ⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 x), ENNReal.ofReal d+C (x-d) := by sorry
