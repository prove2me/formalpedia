-- Prove2me | solution 2 for QuantumBiologicalClocks.T34_threshold_ordering_tur_lt_ep
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:20:26.525041+00:00
-- url     : https://prove2.me/submissions/7272cb4f-bead-4278-a6ff-f152290148a5

theorem solution (Om S : Int) :
    5 * S < S + 8 * Om ↔ S < 2 * Om := by
  exact ⟨fun h => by omega, fun h => by omega⟩
