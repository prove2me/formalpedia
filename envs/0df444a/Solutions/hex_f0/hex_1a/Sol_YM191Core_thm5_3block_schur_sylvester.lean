-- Prove2me | solution 1 for YM191Core.thm5_3block_schur_sylvester
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:36:46.265345+00:00
-- url     : https://prove2.me/submissions/46a08eec-47c9-4f69-8b96-dca68c785a6f

import Theorems.hex_94.hex_04.Thm_YM191Core_add_le_add_right_c
import Theorems.hex_93.hex_b4.Thm_YM191Core_le_add_right_c

open YM191Core

theorem solution (d1 d2 d3 b12sq b23sq : Nat)
    (hdet : d3 * b12sq + d1 * b23sq + 1 ≤ d1 * d2 * d3) :
    d3 * b12sq + 1 ≤ d1 * d2 * d3 :=
  Nat.le_trans (add_le_add_right_c 1 (le_add_right_c (d3 * b12sq) (d1 * b23sq))) hdet
