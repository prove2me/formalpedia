-- Prove2me | solution 2 for QuantumEpigenetics.T28_yamanaka_effective_dilution_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:06:00.318928+00:00
-- url     : https://prove2.me/submissions/dcfea745-7825-4f1c-8599-1c165e01b9fc

theorem solution (kappa delta g p S : Int) :
    let dc_rw := kappa * p * (S - p)
    let dc_dil := (delta + g) * S * S
    dc_rw - dc_dil = (kappa * p * (S - p) - delta * S * S) - g * S * S := by
  dsimp only
  rw [Int.add_mul, Int.add_mul]
  omega
