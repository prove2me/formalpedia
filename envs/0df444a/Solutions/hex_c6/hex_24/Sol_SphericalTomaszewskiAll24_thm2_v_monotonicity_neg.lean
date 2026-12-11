-- Prove2me | solution 1 for SphericalTomaszewskiAll24.thm2_v_monotonicity_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:50:33.431636+00:00
-- url     : https://prove2.me/submissions/ce7258fa-da38-4f0d-9772-491522bc27bb

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem solution (lam0 lam1 v : Int)
    (hlam : lam1 ≤ lam0) (hv : v ≤ 0) :
    lam1 * lam0 + v * lam0 ≤ lam1 * lam0 + v * lam1 := by
  have hnv : 0 ≤ -v := Int.neg_nonneg_of_nonpos hv
  have : (-v) * lam1 ≤ (-v) * lam0 := Int.mul_le_mul_of_nonneg_left hlam hnv
  have h1 : (-v) * lam1 = -(v * lam1) := Int.neg_mul v lam1
  have h2 : (-v) * lam0 = -(v * lam0) := Int.neg_mul v lam0
  omega
