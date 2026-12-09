-- Prove2me | solution 1 for F136SymmetricDesignLeviCore.levi_laplacian_eigenpair_prod
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:15:24.614944+00:00
-- url     : https://prove2.me/submissions/59376497-d79b-4207-b870-dc60d14b664d

theorem solution (k r n0 : Int) (hr : r * r = n0) :
    (k - r) * (k + r) = k * k - n0 := by
  have h : (k - r) * (k + r) = k * k - r * r := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm r k]
    omega
  rw [h, hr]
