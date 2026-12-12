-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.bn_phi_and_2hop_identities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:32:05.270921+00:00
-- url     : https://prove2.me/submissions/620ca727-00d9-4c92-89a7-7dcef3a44b56

import Mathlib

theorem solution (n : Int) :
    2 * n * (2 * n - 3) + 4 * n * (n - 1) * (n - 1)
      = 2 * n * (2 * n * n - 2 * n - 1) ∧
    (2 + 2 * (n - 2)) * (2 * n - 3) + 2 = 4 * n * n - 10 * n + 8 ∧
    2 * (n - 2) * (2 * n - 3) + 4 * (n - 2) = 2 * (n - 2) * (2 * n - 1) ∧
    2 * (n - 2) * (4 * n - 9) * (2 * n - 3) + 8 * (n - 2) * (n - 2)
      = 2 * (n - 2) * (8 * n * n - 26 * n + 19) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
