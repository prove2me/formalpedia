-- Prove2me | solution 1 for SphericalTomaszewskiAll24.sum_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:47:30.920784+00:00
-- url     : https://prove2.me/submissions/9dceeecf-de74-4504-abba-277bb2621044

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ
import Theorems.hex_c9.hex_9b.Thm_SphericalTomaszewskiAll24_sq_nonneg_int

open SphericalTomaszewskiAll24

theorem solution : ∀ (xs : List Int), 0 ≤ (xs.map (fun x => x * x)).sum
  | [] => Int.le_refl 0
  | x :: xs => Int.add_nonneg (sq_nonneg_int x) (solution xs)
