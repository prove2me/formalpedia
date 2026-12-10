-- Prove2me | solution 1 for MitoPolaritonChannelCapacityCert.signaling_margin_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:14:13.768566+00:00
-- url     : https://prove2.me/submissions/f7f1dcee-c9d1-473f-8b07-1c5abf3b05d8

theorem solution (P1 P2 R1 R2 : Int)
    (hP1 : 0 <= P1) (hPle : P1 <= P2) (hR2 : 0 < R2) (hRle : R2 <= R1) :
    P1 * R2 <= P2 * R1 := by
  have h1 : P1 * R2 <= P2 * R2 := Int.mul_le_mul_of_nonneg_right hPle (by omega)
  have h2 : P2 * R2 <= P2 * R1 := Int.mul_le_mul_of_nonneg_left hRle (by omega)
  omega
