-- Prove2me | solution 1 for SeidelTwoGraphSNFCore.twin_contraction_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:53:38.732605+00:00
-- url     : https://prove2.me/submissions/cf3a81e6-f10b-4f83-8917-789502253e27

theorem solution (N k : Nat) (h : N ≥ k) :
    (N - k) + k = N := by
  omega
