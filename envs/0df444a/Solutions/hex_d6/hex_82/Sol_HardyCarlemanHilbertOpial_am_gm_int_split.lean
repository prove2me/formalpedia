-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.am_gm_int_split
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:09:44.944838+00:00
-- url     : https://prove2.me/submissions/e98e0e51-89b7-4c9a-966d-27731919bf09

import Mathlib
import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial 
theorem solution (a b N : Int) (hsum : a + b = N) :
    4 * a * b ≤ if N % 2 = 0 then N ^ 2 else N ^ 2 - 1 := by
  subst hsum
  split_ifs with h
  · nlinarith [sq_nonneg (a-b)]
  · have hne : a - b ≠ 0 := by omega
    have := sq_pos_of_ne_zero hne
    nlinarith
