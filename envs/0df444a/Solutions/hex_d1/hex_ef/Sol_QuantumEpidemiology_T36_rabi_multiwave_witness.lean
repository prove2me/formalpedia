-- Prove2me | solution 1 for QuantumEpidemiology.T36_rabi_multiwave_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:20:26.151456+00:00
-- url     : https://prove2.me/submissions/73fe3b66-a8c6-4432-9474-0157b88cab9d

import Mathlib

theorem solution :
    (16 * (2 * 1 + 64) = 1056) ∧
    (5 * 2 * (1 + 64) = 650) ∧
    (1056 > 650) ∧
    (16 > 2 * 5) := by norm_num
