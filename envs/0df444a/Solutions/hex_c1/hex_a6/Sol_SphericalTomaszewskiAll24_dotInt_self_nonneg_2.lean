-- Prove2me | solution 2 for SphericalTomaszewskiAll24.dotInt_self_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:51:23.463672+00:00
-- url     : https://prove2.me/submissions/a4af27f2-abc7-47ce-8d45-e6736a053c34

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ
import Theorems.hex_c9.hex_9b.Thm_SphericalTomaszewskiAll24_sq_nonneg_int

open SphericalTomaszewskiAll24

theorem solution : ∀ (xs : List Int), 0 ≤ dotInt xs xs
  | [] => Int.le_refl 0
  | x :: xs => Int.add_nonneg (sq_nonneg_int x) (solution xs)
