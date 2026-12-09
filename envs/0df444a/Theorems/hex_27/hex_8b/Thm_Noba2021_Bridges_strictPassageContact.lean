-- Prove2me | Theorems.hex_27.hex_8b.Thm_Noba2021_Bridges_strictPassageContact
-- name    : Noba2021.Bridges.strictPassageContact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:49:04.625336+00:00
-- url     : https://prove2.me/theorems/278bbf6d-aff4-59be-935c-f5c48978dc78
-- title:
--   Finite first open passage has closed contact
-- statement:
--   Right continuity enforces contact with the closed half-line at the passage time.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.strictPassageContact {Ω : Type} (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) (a : ℝ)
    (hR : ∀ t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t) :
    (∀ s : ℝ≥0, 0 < s → (s:WithTop ℝ≥0) < firstAbove Y a ω → Y s ω ≤ a) ∧
    (∀ t : ℝ≥0, firstAbove Y a ω = (t:WithTop ℝ≥0) → a ≤ Y t ω) := by sorry
