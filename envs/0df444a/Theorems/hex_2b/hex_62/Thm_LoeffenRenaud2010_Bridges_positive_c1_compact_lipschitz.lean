-- Prove2me | Theorems.hex_2b.hex_62.Thm_LoeffenRenaud2010_Bridges_positive_c1_compact_lipschitz
-- name    : LoeffenRenaud2010.Bridges.positive_c1_compact_lipschitz
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:26:49.704263+00:00
-- url     : https://prove2.me/theorems/2b62c809-c2d6-55f6-9a4e-1625ceb58b51
-- title:
--   A continuously differentiable function is Lipschitz on each positive compact interval
-- statement:
--   Bound the continuous derivative on the compact interval and apply the mean-value theorem.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

open Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.positive_c1_compact_lipschitz (f : ℝ → ℝ) (hC : ContDiffOn ℝ 1 f (Ioi 0))
    (a b : ℝ) (ha : 0 < a) :
    ∃ C ≥ (0 : ℝ), ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u-f v| ≤ C*|u-v| := by
  sorry
