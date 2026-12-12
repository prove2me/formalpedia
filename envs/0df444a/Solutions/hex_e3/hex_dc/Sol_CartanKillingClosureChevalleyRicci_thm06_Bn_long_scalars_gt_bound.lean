-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm06_Bn_long_scalars_gt_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:04:46.096346+00:00
-- url     : https://prove2.me/submissions/4101db3b-bcb7-49b3-9ef9-04c5077ab903

theorem solution (n : Int) (hn : 3 ≤ n) :
    3 * n - 7 > n - 2 ∧ 5 * n - 8 > n - 2 ∧ 3 * n - 1 > n - 2 ∧ 5 * n - 4 > n - 2 := by omega
