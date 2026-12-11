-- Prove2me | solution 1 for SU2Migdal.parseval_defect_mode_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:16:10.618878+00:00
-- url     : https://prove2.me/submissions/eb24aa15-ea7d-4ff0-abfd-21e6f7a3d8d3

import Mathlib
import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2
theorem solution (n : Nat) (hn : 1 ≤ n) :
    ((n : Int) + 1) * ((n : Int) + 1) - 1 = casimir4 n ∧ casimir4 n ≥ 3 := by
  unfold casimir4
  have : (1:Int) ≤ n := by exact_mod_cast hn
  constructor
  · ring
  · nlinarith
