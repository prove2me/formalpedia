-- Prove2me | solution 1 for SeidelTwoGraphSNFCore.conference_snf_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:55:53.920802+00:00
-- url     : https://prove2.me/submissions/217482cf-410e-4ba7-b1b1-eb86430629d4

theorem solution (k : Nat) :
    (2 * k + 1) + (2 * k + 1) = (4 * k + 1) + 1 := by
  omega
