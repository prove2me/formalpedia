-- Prove2me | Theorems.hex_23.hex_3c.Thm_LoeffenRenaud2010_Bridges_barrier_dominance_from_slopes
-- name    : LoeffenRenaud2010.Bridges.barrier_dominance_from_slopes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:08:54.311585+00:00
-- url     : https://prove2.me/theorems/233c16df-ebf6-5d15-a6c2-832305cdb946
-- title:
--   Barrier comparison follows from nonnegative difference slopes
-- statement:
--   The difference is zero below zero, proportional to the increasing scale function below the optimal barrier, and has nonnegative derivative up to the point of comparison.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.barrier_dominance_from_slopes (d W : ℝ → ℝ) (b x a : ℝ)
    (hb : 0 ≤ b) (hbx : b < x) (ha : 0 ≤ a)
    (hW : Monotone W) (hWb : 0 ≤ W b)
    (hneg : ∀ y < 0, d y = 0)
    (hbelow : ∀ y ∈ Icc 0 b, d y = a * W y)
    (hc : ContinuousOn d (Icc b x))
    (hsl : ∀ y ∈ Ioo b x, ∃ s : ℝ, 0 ≤ s ∧ HasDerivAt d s y) :
    0 ≤ d x ∧ ∀ y ≤ x, d y ≤ d x := by
  sorry
