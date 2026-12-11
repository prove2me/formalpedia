-- Prove2me | solution 1 for AirrF39SrgSedentariness.sq_ge_four
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:28:44.513532+00:00
-- url     : https://prove2.me/submissions/26063db3-7e50-447d-97b6-e50b9bc20d0d

theorem solution (k : Nat) : (k + 2) * (k + 2) ≥ 4 := by
  have : (k + 2) * (k + 2) ≥ 2 * 2 := Nat.mul_le_mul (by omega) (by omega)
  omega
