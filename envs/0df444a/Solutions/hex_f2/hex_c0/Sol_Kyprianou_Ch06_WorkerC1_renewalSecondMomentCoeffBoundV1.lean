-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.renewalSecondMomentCoeffBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:38:54.383506+00:00
-- url     : https://prove2.me/submissions/1e2959e1-8813-4b05-addc-19e521b2ffb2

import Mathlib
open Filter Topology
open scoped NNReal ENNReal

theorem solution
    (q r : Real) (hr0 : 0 ≤ r) (hrq : r ≤ q) (hq1 : q < 1) :
    (1 - q) * (1 + q) / (1 - r) ≤ 2 := by
  have hq0 : 0 ≤ q := le_trans hr0 hrq
  have h1r : (0 : Real) < 1 - r := by linarith
  rw [div_le_iff₀ h1r]
  nlinarith [sq_nonneg (1 - q), sq_nonneg q, sq_nonneg r]
