-- Prove2me | solution 1 for TapeMulV2.newtonStep_lt_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:04:40.732687+00:00
-- url     : https://prove2.me/submissions/7ee3a12a-5e38-4e6b-bab3-0400075c15d6

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_28.hex_3c.Thm_TapeMulV2_newtonStep_ge_self_iff

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (N s : Nat) (hs : 0 < s) (hgt : N < s * s) :
    newtonStep N s < s := by
  match Nat.lt_or_ge (newtonStep N s) s with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
      have := (newtonStep_ge_self_iff N s hs).mp hge
      omega
