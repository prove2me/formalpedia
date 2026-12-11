-- Prove2me | solution 1 for RechtReComplete45.evalPoly_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:58:36.944789+00:00
-- url     : https://prove2.me/submissions/dc2142fc-b51c-428e-943c-3f71f55664cd

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open RechtReComplete45

theorem solution (cs : List Int) (y : Int) (hy : y ≥ 0)
    (hcs : ∀ c ∈ cs, c ≥ 0) : evalPoly cs y ≥ 0 := by
  induction cs with
  | nil => simp [evalPoly]
  | cons a rest ih =>
    have h1 : a ≥ 0 := hcs a (by simp)
    have h2 := ih (fun c hc => hcs c (by simp [hc]))
    simp only [evalPoly]
    nlinarith [mul_nonneg hy h2]
