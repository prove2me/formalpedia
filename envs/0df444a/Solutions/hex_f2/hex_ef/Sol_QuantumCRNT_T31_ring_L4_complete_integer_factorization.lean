-- Prove2me | solution 1 for QuantumCRNT.T31_ring_L4_complete_integer_factorization
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:41:14.530708+00:00
-- url     : https://prove2.me/submissions/512fbd90-4fc3-4d98-83fd-0d634bc010bd

import Mathlib.Tactic.Ring

theorem solution (lam s : Int) :
    (lam + s) * (lam * lam + 5 * s * lam + 12 * (s * s)) =
    lam * lam * lam + 6 * s * (lam * lam) + 17 * (s * s) * lam + 12 * (s * s * s) := by ring
