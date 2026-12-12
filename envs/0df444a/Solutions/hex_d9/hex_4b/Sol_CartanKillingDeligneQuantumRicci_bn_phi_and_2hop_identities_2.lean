-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.bn_phi_and_2hop_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:33:07.878628+00:00
-- url     : https://prove2.me/submissions/5c300308-6e63-40a9-8852-2c04f730dd0e

theorem solution (n : Int) :
    2 * n * (2 * n - 3) + 4 * n * (n - 1) * (n - 1)
      = 2 * n * (2 * n * n - 2 * n - 1) ∧
    (2 + 2 * (n - 2)) * (2 * n - 3) + 2 = 4 * n * n - 10 * n + 8 ∧
    2 * (n - 2) * (2 * n - 3) + 4 * (n - 2) = 2 * (n - 2) * (2 * n - 1) ∧
    2 * (n - 2) * (4 * n - 9) * (2 * n - 3) + 8 * (n - 2) * (n - 2)
      = 2 * (n - 2) * (8 * n * n - 26 * n + 19) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
