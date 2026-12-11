-- Prove2me | solution 1 for QuantumEcology.T34_hadamard_gram_optimality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:19:57.238545+00:00
-- url     : https://prove2.me/submissions/57ab262d-60c3-4fef-a129-2e1dd03ea0f4

import Mathlib.Tactic

theorem solution (N p : Int) :
    N * N - p * p ≤ N * N := by nlinarith [sq_nonneg p]
