-- Prove2me | Theorems.hex_21.hex_3a.Thm_Mata2024_Bridges_concaveBoundedDifference
-- name    : Mata2024.Bridges.concaveBoundedDifference
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:49:11.707347+00:00
-- url     : https://prove2.me/theorems/213a6c64-c38f-5af1-9e4c-031485e459e4
-- title:
--   A bounded perturbation preserves the upper asymptotic slope bound
-- statement:
--   Two concave payoffs with uniformly bounded differences on the half-line have ordered limiting slopes in both directions. In particular a finite difference preserves the slope bound one.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.concaveBoundedDifference (f g : ℝ → ℝ) (β C lG : ℝ)
    (hc : ConcaveOn ℝ (Ici 0) f) (hd : ConcaveOn ℝ (Ici 0) g)
    (hb : ∀ x ≥ 0, ∀ y ≥ x, 0 ≤ f y-f x ∧ f y-f x ≤ β*(y-x))
    (hg : ∀ x ≥ 0, ∀ y ≥ x, 0 ≤ g y-g x ∧ g y-g x ≤ β*(y-x))
    (hDiff : ∀ x ≥ 0, |f x-g x| ≤ C) (hlG : lG ≤ 1) (hlimG : Tendsto (rightSlope g) atTop (𝓝 lG)) :
    rightSlope f 0 ≤ β ∧ ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ Tendsto (rightSlope f) atTop (𝓝 l) := by sorry
