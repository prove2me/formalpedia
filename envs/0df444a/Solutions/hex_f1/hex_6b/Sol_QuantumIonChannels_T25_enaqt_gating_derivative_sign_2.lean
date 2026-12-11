-- Prove2me | solution 2 for QuantumIonChannels.T25_enaqt_gating_derivative_sign
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:20:47.234304+00:00
-- url     : https://prove2.me/submissions/61d97d27-b310-42ee-96b4-8426abddc866

theorem solution (A y V : Int) :
    (A * A + A * y + V * V) - A * (2 * A + y) = V * V - A * A := by
  have h : A * (2 * A + y) = 2 * (A * A) + A * y := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm A 2, Int.mul_assoc]
  rw [h]
  omega
