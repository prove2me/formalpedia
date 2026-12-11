-- Prove2me | solution 1 for Airr_9FWRP4.b16_beats_failing_b2_strictly
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:27:11.099199+00:00
-- url     : https://prove2.me/submissions/b63d9a44-5338-4a6b-82be-df4a457aca74

theorem solution
    (N16 D16 N2 D2 : Nat)
    (h_pos : 0 < D2)
    (h_b16 : N16 < D16)
    (h_b2 : D2 ≤ N2) :
    N16 * D2 < D16 * N2 := by
  calc N16 * D2 < D16 * D2 := Nat.mul_lt_mul_of_pos_right h_b16 h_pos
    _ ≤ D16 * N2 := Nat.mul_le_mul_left _ h_b2
