-- Prove2me | solution 1 for TwinModuleCore.multipartite3_rank
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:22:43.818122+00:00
-- url     : https://prove2.me/submissions/76329adb-66e4-4b71-86ea-61a18b822526

theorem solution (a b c : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (a - 1) + (b - 1) + (c - 1) + 2 = a + b + c - 1 := by
  omega
