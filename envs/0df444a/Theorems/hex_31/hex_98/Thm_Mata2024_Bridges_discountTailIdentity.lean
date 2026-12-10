-- Prove2me | Theorems.hex_31.hex_98.Thm_Mata2024_Bridges_discountTailIdentity
-- name    : Mata2024.Bridges.discountTailIdentity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:09:16.816404+00:00
-- url     : https://prove2.me/theorems/31982568-fdcc-5d1d-9c97-b063396869dd
-- title:
--   Tail density of a variable-rate discount
-- statement:
--   The integrated hazard generates an absolutely continuous discount whose negative derivative integrates to its current value on the remaining half-line.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.discountTailIdentity (k : ℝ → ℝ) (hk : Measurable k) (a b : ℝ) (ha : 0 < a)
    (hB : ∀ t, a ≤ k t ∧ k t ≤ b) :
    let D (t : ℝ) := Real.exp (-(∫ u in (0:ℝ)..t,k u))
    ∀ t ≥ 0, IntegrableOn (fun u => k u*D u) (Ioi t) ∧
      (∫ u in Ioi t,k u*D u) = D t := by sorry
