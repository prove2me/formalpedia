-- Prove2me | solution 1 for BealCycle19.ell11_and_ell31_q5_universal_kill
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:28:11.157789+00:00
-- url     : https://prove2.me/submissions/c10c9617-9156-4b62-9301-e4c092ee81fb

theorem solution (a5 : Int)
    (hhasse : a5 * a5 ≤ 20) (htors : (6 - a5) % 3 = 0) :
    (a5 % 11 ≠ 2 ∧ a5 % 11 ≠ 9 ∧ (6 : Int) % 11 ≠ 2 ∧ (6 : Int) % 11 ≠ 9 ∧
     (-6 : Int) % 11 ≠ 2 ∧ (-6 : Int) % 11 ≠ 9) ∧
    (a5 % 31 ≠ 8 ∧ a5 % 31 ≠ 23 ∧ (6 : Int) % 31 ≠ 8 ∧ (6 : Int) % 31 ≠ 23 ∧
     (-6 : Int) % 31 ≠ 8 ∧ (-6 : Int) % 31 ≠ 23) := by
  have hhi : a5 ≤ 4 := by
    if h : a5 ≥ 5 then
      have hsq : 5 * 5 ≤ a5 * a5 := Int.mul_le_mul h h (by omega) (by omega)
      omega
    else omega
  have hlo : -4 ≤ a5 := by
    if h : a5 ≤ -5 then
      have hn : 5 ≤ -a5 := by omega
      have hsq : 5 * 5 ≤ (-a5) * (-a5) := Int.mul_le_mul hn hn (by omega) (by omega)
      have heq : (-a5) * (-a5) = a5 * a5 := Int.neg_mul_neg a5 a5
      omega
    else omega
  omega
