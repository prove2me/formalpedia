-- Prove2me | solution 1 for SignedGraphDnSNFCore.neg_star_unified_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:54:53.195522+00:00
-- url     : https://prove2.me/submissions/b4d6338d-d38f-44fc-aebf-8b43cb61711a

theorem solution (n r : Nat) :
    2 * 2 * (r * (n - 1 - r) * n) = 4 * r * (n - 1 - r) * n := by
  have h4 : 2 * 2 = 4 := rfl
  rw [h4, Nat.mul_assoc 4 r (n - 1 - r), Nat.mul_assoc 4 (r * (n - 1 - r)) n]
