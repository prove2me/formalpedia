-- Prove2me | solution 1 for QuantumChannelDiscrimination.wh_multicopy_parity_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:08:49.494403+00:00
-- url     : https://prove2.me/submissions/bb3948a6-db75-43c4-8916-55cb079d766c

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution : ∀ (k : Nat),
    (k % 2 = 0 → 1 - altSign k = 0) ∧ (k % 2 = 1 → 1 - altSign k = 2)
  | 0 => by simp [altSign]
  | k + 1 => by
    have ih := solution k
    simp only [altSign]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hk : k % 2 = 1 := by omega
      have := ih.2 hk; omega
    · have hk : k % 2 = 0 := by omega
      have := ih.1 hk; omega
