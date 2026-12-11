-- Prove2me | solution 1 for WignerMomentMagic.T15_sharma_B3_universal_ceiling_one
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:26.855799+00:00
-- url     : https://prove2.me/submissions/14aab07e-619b-4c9b-b494-770da335a897

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Mathlib.Tactic

open WignerMomentMagic


theorem solution (P b : Int) (hP0 : 0 ≤ P) (hb : -P ≤ b) :
    P * P - b ≤ P * (1 + 2 * P + b) := by nlinarith [mul_nonneg (show (0:Int) ≤ P + 1 by omega) (show (0:Int) ≤ P + b by omega)]
