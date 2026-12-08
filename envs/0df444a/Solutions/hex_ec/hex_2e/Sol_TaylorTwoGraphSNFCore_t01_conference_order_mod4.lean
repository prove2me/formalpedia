-- Prove2me | solution 1 for TaylorTwoGraphSNFCore.t01_conference_order_mod4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T10:17:02.031601+00:00
-- url     : https://prove2.me/submissions/97044eb4-21e9-43f8-82a5-9cb88dd19672

theorem solution (k : Nat) : (4 * k + 1 + 1) % 2 = 0 := by omega
