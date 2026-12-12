-- Prove2me | solution 1 for Helfgott.g2_tail_ok_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T14:49:22.571934+00:00
-- url     : https://prove2.me/submissions/f8506b77-c0e9-48f3-8aba-d961de031105
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7e.hex_ab.Def_V2T22a_G2TailNumCore
import Theorems.hex_f1.hex_7a.Thm_Helfgott_g2_tail_Phi_book
import Theorems.hex_6a.hex_8f.Thm_Helfgott_g2_tail_outerC_book

open TernaryGoldbach.MinorArcs.G2TailNum

theorem solution :
    (sV.Phi = 814940993196246650988643 ∧
      outerC sV.tv sV.dl.reverse 5000 =
        39974717715721261117728802693483729514802697639698853009160571) :=
  ⟨Helfgott.g2_tail_Phi_book, Helfgott.g2_tail_outerC_book⟩
