-- Prove2me | solution 2 for MatroidHStarCore.cert_bernstein_k5_s4_u_ge_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:39:37.438232+00:00
-- url     : https://prove2.me/submissions/363ebb7c-f76c-4df4-b5f7-42611885e1ac

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W
import Theorems.hex_b5.hex_9b.Thm_MatroidHStarCore_bernstein_nonneg_of_all_nonneg

open MatroidHStarCore

theorem solution (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ evalHomog 10 poly_k5_s4_u_ge_1 x (x + y) :=
  bernstein_nonneg_of_all_nonneg 10 poly_k5_s4_u_ge_1 (by decide) x y hx hy
