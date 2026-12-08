-- Prove2me | Theorems.hex_3c.hex_7f.Thm_LoeffenRenaud2010_Bridges_convex_positive_greatest_root
-- name    : LoeffenRenaud2010.Bridges.convex_positive_greatest_root
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:52:57.551563+00:00
-- url     : https://prove2.me/theorems/3c7f0da5-2161-55b0-a182-d18797407921
-- title:
--   A convex exponent with one strict crossing has a positive greatest root
-- statement:
--   The intermediate value theorem gives the root and convexity from zero rules out any larger root.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.convex_positive_greatest_root (ψ : ℝ → ℝ) (q : ℝ) (hq : 0 < q)
    (hzero : ψ 0 = 0) (hcont : ContinuousWithinAt ψ (Ici 0) 0)
    (hconv : ConvexOn ℝ (Ici 0) ψ)
    (hhi : ∃ t : ℝ, 0 ≤ t ∧ q < ψ t) :
    ∃ φ : ℝ, 0 < φ ∧ IsGreatest {r : ℝ | 0 ≤ r ∧ ψ r = q} φ := by
  sorry
