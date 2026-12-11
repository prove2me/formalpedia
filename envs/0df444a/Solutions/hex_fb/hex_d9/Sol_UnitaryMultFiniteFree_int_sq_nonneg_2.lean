-- Prove2me | solution 2 for UnitaryMultFiniteFree.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:12:38.157626+00:00
-- url     : https://prove2.me/submissions/ab4ddc07-54e7-48f3-85f1-2c8d5daa80e3

theorem solution (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      change (-(Int.ofNat (n + 1))) * (-(Int.ofNat (n + 1))) = Int.ofNat ((n + 1) * (n + 1))
      rw [Int.neg_mul_neg]
      rfl
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))
