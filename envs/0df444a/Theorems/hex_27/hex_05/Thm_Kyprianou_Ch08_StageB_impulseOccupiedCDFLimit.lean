-- Prove2me | Theorems.hex_27.hex_05.Thm_Kyprianou_Ch08_StageB_impulseOccupiedCDFLimit
-- name    : Kyprianou.Ch08.StageB.impulseOccupiedCDFLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:49:43.675248+00:00
-- url     : https://prove2.me/theorems/270549b6-0f07-509e-9ee9-3f40f4f6409a
-- title:
--   Nonsingular delayed occupation CDF secant limit
-- statement:
--   At a positive right scale derivative, the renewal CDF right secants converge to the derivative-normalized CDF.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
open Set Filter
open scoped Topology

theorem Kyprianou.Ch08.StageB.impulseOccupiedCDFLimit (W J : ℝ → ℝ) (x a y s : ℝ) (hs : 0 < s)
    (hW : HasDerivWithinAt W s (Ici a) a)
    (hJ : HasDerivWithinAt J (W y) (Ici y) y)
    (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hzero : Tendsto d atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop, W a < W (a+d n)) ∧
    Tendsto (fun n => W (a-x) * ((J (y+d n)-J y) / (W (a+d n)-W a)) - J (max (y-x) 0))
      atTop (𝓝 (W (a-x) * (W y / s) - J (max (y-x) 0))) := by sorry
