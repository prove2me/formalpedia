-- Prove2me | solution 2 for Airr_9CEV3D.binom_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:52:23.555105+00:00
-- url     : https://prove2.me/submissions/6f57ebe9-f161-458a-bcc2-8d357b2db33b

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution {a b : Nat} (hab : a < b) : binom a b = 0 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => omega
    | succ _ => rfl
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      simp [binom, ih (by omega : a < b), ih (by omega : a < b + 1)]
