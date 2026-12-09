-- Prove2me | solution 2 for CriticalSparseQ2.cert_k3_2k1_minpoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:09:33.751712+00:00
-- url     : https://prove2.me/submissions/d5180d15-174a-4836-87b2-024b0d23b86c

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem solution :
    ∀ i j, i < 5 → j < 5 → intSum 5 (fun t => A_exc_plus_I i t * A_exc_quad t j) = 0 := by
  intro i j hi hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => decide
  | _ + 5, _ => exact False.elim (by omega)
  | _, _ + 5 => exact False.elim (by omega)
