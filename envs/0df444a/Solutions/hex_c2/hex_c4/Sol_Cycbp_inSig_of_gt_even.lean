-- Prove2me | solution 1 for Cycbp.inSig_of_gt_even
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:33:14.035544+00:00
-- url     : https://prove2.me/submissions/f05d220b-be8a-4e1b-ac37-5ad7f0d1362f

import Definitions.hex_6b.hex_26.Def_Cycbp_Sylvester
import Theorems.hex_f3.hex_ed.Thm_Cycbp_inSig_of_even_gt
import Mathlib.Tactic.LinearCombination

open Cycbp

theorem solution {k : ℕ} (hk : 4 ≤ k) (heven : Even k) {X : ℤ} (hXe : Even X)
    (hX : (k : ℤ) ^ 2 - 6 * k + 4 < 2 * X) : InSig k X := by
  exact inSig_of_even_gt hk heven hXe hX
