-- Prove2me | solution 1 for RGraphMycielskianSNFCore.coupling_dim_ge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:45:40.80532+00:00
-- url     : https://prove2.me/submissions/272ca30d-ff4b-4a86-90fd-487d062c3635

theorem solution (n m : Nat) (h1 : n - 1 <= m) (h2 : n - 1 <= m - (n - 1)) :
    (n - 1) + ((m - (n - 1)) - (n - 1)) + (n - 1) = m := by
  omega
