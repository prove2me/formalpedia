-- Prove2me | solution 1 for GromovDistanceSNFCore.gromov_offblock_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:04:38.667996+00:00
-- url     : https://prove2.me/submissions/bd3e0fb8-6bb5-4b6d-b3cf-dd90788f27be

theorem solution (a b c : Int) :
    (a + c) - (b + c) - a + b = 0 := by
  omega
