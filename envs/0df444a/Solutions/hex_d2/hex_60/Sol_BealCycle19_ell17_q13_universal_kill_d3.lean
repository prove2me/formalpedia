-- Prove2me | solution 1 for BealCycle19.ell17_q13_universal_kill_d3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:28:38.86317+00:00
-- url     : https://prove2.me/submissions/dbd31a3f-5671-47f1-b616-f24ded168918

theorem solution (a13 : Int)
    (hhasse : a13 * a13 ≤ 52) (htors : (14 - a13) % 3 = 0) :
    a13 % 17 ≠ 0 ∧ (14 : Int) % 17 ≠ 0 ∧ (-14 : Int) % 17 ≠ 0 := by
  have hhi : a13 ≤ 7 := by
    if h : a13 ≥ 8 then
      have hsq : 8 * 8 ≤ a13 * a13 := Int.mul_le_mul h h (by omega) (by omega)
      omega
    else omega
  have hlo : -7 ≤ a13 := by
    if h : a13 ≤ -8 then
      have hn : 8 ≤ -a13 := by omega
      have hsq : 8 * 8 ≤ (-a13) * (-a13) := Int.mul_le_mul hn hn (by omega) (by omega)
      have heq : (-a13) * (-a13) = a13 * a13 := Int.neg_mul_neg a13 a13
      omega
    else omega
  omega
