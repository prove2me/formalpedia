-- Prove2me | solution 2 for QuantumSynapticPlasticity.T29_exact_rational_equilibrium_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:09:12.258217+00:00
-- url     : https://prove2.me/submissions/5326ef22-5edc-4bb9-a796-b04d4fb9162a

import Mathlib.Tactic

theorem solution :
    ((4 - 1) * (1 + 2) = 9) ∧
    (9 * 1 = 9) ∧
    (4 + 1 + 1 = 6) ∧
    (2 * 3 = 6) := by norm_num
