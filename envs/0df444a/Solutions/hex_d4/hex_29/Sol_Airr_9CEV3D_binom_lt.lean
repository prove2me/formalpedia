-- Prove2me | solution 1 for Airr_9CEV3D.binom_lt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:50:26.590873+00:00
-- url     : https://prove2.me/submissions/134cb760-250a-48bf-adbf-7ef21b4e92cf

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution {a b : Nat} (hab : a < b) : binom a b = 0 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => omega
    | succ b => simp [binom]
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [binom]
      rw [ih (by omega), ih (by omega)]