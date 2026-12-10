-- Prove2me | Theorems.hex_3d.hex_20.Thm_Mata2024_Bridges_strictThreshold
-- name    : Mata2024.Bridges.strictThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:15:09.804093+00:00
-- url     : https://prove2.me/theorems/3d200718-925c-57cb-9570-a2fed0196582
-- title:
--   Strict sublevel threshold for a decreasing right-continuous function
-- statement:
--   The threshold brackets the sublevel inequalities and is a positive exact crossing if the function is continuous and starts above one.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.strictThreshold (g : ℝ → ℝ)
    (hM : AntitoneOn g (Ici 0)) (hr : ∀ b ≥ 0, ContinuousWithinAt g (Ici b) b)
    (l : ℝ) (hl : l < 1) (hL : Tendsto g atTop (𝓝 l)) :
    let S := {b : ℝ | 0 ≤ b ∧ g b < 1}
    let b := sInf S
    S.Nonempty ∧ 0 ≤ b ∧
    (∀ a ≥ 0, a < b → 1 ≤ g a) ∧ (∀ a ≥ b, g a ≤ 1) ∧
    (1 < g 0 → 0 < b) ∧
    (ContinuousOn g (Ici 0) → 1 < g 0 → 0 < b ∧ g b = 1) := by sorry
