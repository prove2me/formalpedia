-- Prove2me | Theorems.hex_05.hex_80.Thm_Renaud2019_Parisian_Bridges_slidingStepSequence
-- name    : Renaud2019.Parisian.Bridges.slidingStepSequence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:06:40.033777+00:00
-- url     : https://prove2.me/theorems/058071f3-dafb-5561-ae4d-3a6757c99fdc
-- title:
--   Sliding step sequence
-- statement:
--   The sliding step sequence step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.OrderClosed

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.slidingStepSequence (A : ℝ → ℝ → Prop)
    (hA : ∀ ε > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), A ε h) :
    ∃ h ε : ℕ → ℝ, (∀ n, 0 < h n ∧ h n ≤ 1) ∧ Tendsto h atTop (𝓝 0) ∧
      (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ n, A (ε n) (h n) := by sorry
