-- Prove2me | solution 2 for Airr_8SKAEV.pow3_even_mod4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:50:04.295168+00:00
-- url     : https://prove2.me/submissions/56186cec-9e77-4de4-bbe2-97a44fc141f4

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (s : Nat) : 3 ^ (2 * s) % 4 = 1 := by
  induction s with
  | zero => decide
  | succ k ih =>
    have heq : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [heq, Nat.pow_add]
    omega
