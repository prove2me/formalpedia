-- Prove2me | solution 1 for F136SymmetricDesignLeviCore.pg2q_design_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:14:10.448115+00:00
-- url     : https://prove2.me/submissions/e2ff91f3-66ea-4778-a28f-dbe03afe42e3

theorem solution (q : Int) :
    (q + 1) * q = (q * q + q + 1) - 1 := by
  have h : (q + 1) * q = q * q + q := by rw [Int.add_mul, Int.one_mul]
  omega
