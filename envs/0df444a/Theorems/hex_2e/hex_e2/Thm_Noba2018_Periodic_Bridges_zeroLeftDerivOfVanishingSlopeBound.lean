-- Prove2me | Theorems.hex_2e.hex_e2.Thm_Noba2018_Periodic_Bridges_zeroLeftDerivOfVanishingSlopeBound
-- name    : Noba2018.Periodic.Bridges.zeroLeftDerivOfVanishingSlopeBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:36:16.983825+00:00
-- url     : https://prove2.me/theorems/2ee2080a-ebb3-5df7-a585-f95c62a25492
-- title:
--   Zero jet at the end of a zero half-line
-- statement:
--   Use exact one-sided slope limits and the vanishing upper bound on the right.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.zeroLeftDerivOfVanishingSlopeBound (F H : ℝ → ℝ)
    (hF : ∀ t ≤ 0, F t = 0)
    (hH : Tendsto H (𝓝[>] (0:ℝ)) (𝓝 0))
    (hB : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), |F t| ≤ t*H t) :
    HasDerivAt F 0 0 := by sorry
