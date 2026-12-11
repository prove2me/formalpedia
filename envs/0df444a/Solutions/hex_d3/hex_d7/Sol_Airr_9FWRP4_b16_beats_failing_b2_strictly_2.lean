-- Prove2me | solution 2 for Airr_9FWRP4.b16_beats_failing_b2_strictly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:27:36.235923+00:00
-- url     : https://prove2.me/submissions/7934a547-8435-4fd9-877b-bf926517f6df

theorem solution
    (N16 D16 N2 D2 : Nat)
    (h_pos : 0 < D2)
    (h_b16 : N16 < D16)
    (h_b2 : D2 ≤ N2) :
    N16 * D2 < D16 * N2 := by
  have h1 : N16 * D2 < D16 * D2 := Nat.mul_lt_mul_of_pos_right h_b16 h_pos
  have h2 : D16 * D2 ≤ D16 * N2 := Nat.mul_le_mul_left D16 h_b2
  exact Nat.lt_of_lt_of_le h1 h2
