-- Prove2me | solution 1 for TaylorTwoGraphSNFCore.t03_taylor_degree_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T10:18:16.238508+00:00
-- url     : https://prove2.me/submissions/18157ee8-03bc-44ad-96fb-c03b4d2575b8

theorem solution (v k c1 : Nat) (hk : k = v - 1) (hv : v >= 1) (hc1 : c1 <= k) :
    1 + (k - c1) + c1 = v := by omega
