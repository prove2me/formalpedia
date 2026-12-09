-- Prove2me | solution 1 for DistanceLaplacianSNFCore.split_dl_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:50:53.358241+00:00
-- url     : https://prove2.me/submissions/0a960d47-cc8a-454b-872f-1795b1a17635

theorem solution (a b : Nat) (ha : 2 <= a) (hb : 2 <= b) :
    2 + min (a - 2) (b - 2) + (max (a - 2) (b - 2) - min (a - 2) (b - 2))
      + min (a - 2) (b - 2) + 1 + 1 = a + b := by
  omega
