-- Prove2me | solution 1 for QuantumSynapticPlasticity.T29_exact_rational_equilibrium_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:09:03.757295+00:00
-- url     : https://prove2.me/submissions/4a2b4b3d-4d68-4661-87d0-05de31c0f1da

import Mathlib.Tactic

theorem solution :
    ((4 - 1) * (1 + 2) = 9) ∧
    (9 * 1 = 9) ∧
    (4 + 1 + 1 = 6) ∧
    (2 * 3 = 6) := by norm_num
