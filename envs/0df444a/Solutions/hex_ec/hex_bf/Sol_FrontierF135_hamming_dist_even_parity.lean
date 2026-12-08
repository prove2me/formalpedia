-- Prove2me | solution 1 for FrontierF135.hamming_dist_even_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:28:53.174493+00:00
-- url     : https://prove2.me/submissions/1c80e25b-8ef5-4ca3-8a10-b87a5abe6de3

theorem solution (wu wv dotuv : Int) (hu : wu % 2 = 0) (hv : wv % 2 = 0) :
    (wu + wv - 2 * dotuv) % 2 = 0 := by omega
