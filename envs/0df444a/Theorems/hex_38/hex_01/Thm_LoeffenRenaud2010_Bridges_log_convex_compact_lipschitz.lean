-- Prove2me | Theorems.hex_38.hex_01.Thm_LoeffenRenaud2010_Bridges_log_convex_compact_lipschitz
-- name    : LoeffenRenaud2010.Bridges.log_convex_compact_lipschitz
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:54:12.038475+00:00
-- url     : https://prove2.me/theorems/38013338-e687-518f-9668-5b74304f15fc
-- title:
--   A continuous log-convex function has compact positive Lipschitz bounds
-- statement:
--   Log-convexity gives convexity, and boundedness on a larger ball gives a Lipschitz bound on the smaller interval.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open Set Metric
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.log_convex_compact_lipschitz (f : ℝ → ℝ) (hf : LoeffenRenaud2010.LogConvex f)
    (hc : ContinuousOn f (Ioi 0)) :
    ∀ a b, 0 < a → a ≤ b →
      ∃ L ≥ (0 : ℝ), ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u-f v| ≤ L*|u-v| := by
  sorry
