-- Prove2me | solution 1 for QuantumIonChannels.T11_witness_E_equals_W
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:17:05.604558+00:00
-- url     : https://prove2.me/submissions/c612b571-b768-47e5-adc1-9529f57b59e2

theorem solution (W : Int) :
    let V := -W
    let E := W
    V * V - 2 * E * V - W * W = 2 * (W * W) := by
  intro V E
  dsimp only [V, E]
  rw [Int.neg_mul_neg, Int.mul_neg, Int.mul_assoc]
  omega
