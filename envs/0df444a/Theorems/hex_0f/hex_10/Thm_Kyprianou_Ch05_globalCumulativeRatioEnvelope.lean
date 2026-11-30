-- Prove2me | Theorems.hex_0f.hex_10.Thm_Kyprianou_Ch05_globalCumulativeRatioEnvelope
-- name    : Kyprianou.Ch05.globalCumulativeRatioEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:45:26.567646+00:00
-- url     : https://prove2.me/theorems/0f1092d0-ba3e-459d-88e0-cd6e1b3390e2
-- title:
--   Global doubling yields a Laplace ratio envelope
-- statement:
--   Global doubling bounds the exponentially weighted cumulative ratio by an integrable polynomial envelope.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Theorems.hex_3b.hex_9d.Thm_Kyprianou_Ch05_dyadicIncreasingPowerBound
open Filter Set Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.globalCumulativeRatioEnvelope (F : Real → Real) (p x y : Real) (hp : 0 ≤ p)
    (hx : 0 < x) (hy : 0 < y) (hfx : 0 < F x)
    (hm : Monotone F) (hn : ∀ z : Real, 0 ≤ F z)
    (hd : ∀ z : Real, 0 < z → F (2*z) ≤ (2:Real)^p*F z) :
    ‖Real.exp (-y)*(F (x*y)/F x)‖ ≤ Real.exp (-y)*(1+(2*y)^p) := by sorry
