-- Prove2me | Theorems.hex_23.hex_8c.Thm_MindUploadOpen_HeterogeneousStability_box_invariant
-- name    : MindUploadOpen.HeterogeneousStability.box_invariant
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:23:51.95697+00:00
-- url     : https://prove2.me/theorems/238c67cf-b65c-5f8a-88e0-3e4e214d1880
-- title:
--   Known result AA.1: forward invariance of the activity region
-- statement:
--   If a solution of the saturated firing-rate model with positive leak rates starts in the activity region, it remains in the activity region at all nonnegative times. Diagonal stability of the coupling matrix is not needed.
-- source:
--   William Retnaraj, Simone Betteti, Alexander Davydov, Francesco Bullo, and Jorge Cortés, Timescale Limits of Linear-Threshold Networks, arXiv:2604.16710v1, 17 April 2026, https://arxiv.org/html/2604.16710v1 . Appendix A, Lemma AA.1. The formal statement quantifies over all classical forward solutions and does not impose the invariance as a premise.

import Definitions.hex_93.hex_ec.Def_MOP_HeterogeneousStability

open MindUploadOpen.HeterogeneousStability

theorem MindUploadOpen.HeterogeneousStability.box_invariant
    (n : ℕ) (hn : 0 < n) (W : Matrix (Fin n) (Fin n) ℝ) (d u : State n)
    (hd : PositiveLeak d) :
    ForwardInvariant (rateBox d) (rateField W d u) := by sorry
