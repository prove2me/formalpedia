-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.cauchy_schwarz_2d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:57:33.657249+00:00
-- url     : https://prove2.me/submissions/83108b5c-54f5-43a4-831b-cf8473ac7771

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.GCD.Basic
import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (a b c d : Int) :
    (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d) := by
  nlinarith [sq_nonneg (a * d - b * c)]
