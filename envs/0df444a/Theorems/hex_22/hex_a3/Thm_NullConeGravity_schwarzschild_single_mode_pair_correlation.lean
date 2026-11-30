-- Prove2me | Theorems.hex_22.hex_a3.Thm_NullConeGravity_schwarzschild_single_mode_pair_correlation
-- name    : NullConeGravity.schwarzschild_single_mode_pair_correlation
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:18:47.734905+00:00
-- url     : https://prove2.me/theorems/22a3a93f-ccaa-5a77-94c5-cf0ae50b812a
-- title:
--   Schwarzschild Eq. (5.75) — Normalized two-mode thermal pair correlation
-- statement:
--   For $t=b\omega>0$ put $x=e^{-t}$ and assign the equal-occupation pair coefficient $c_n=\sqrt{1-x^2}\,x^n$. The squared coefficients sum to one, and the pair-annihilation series $\sum_{n\geq 0}(n+1)c_n c_{n+1}$ converges to $1/(2\sinh t)$. This is the single-mode coefficient calculation with the oscillator state supplied.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, Eq. (5.75). https://arxiv.org/html/2611.34924v1#S5.E75

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real

theorem NullConeGravity.schwarzschild_single_mode_pair_correlation (t : ℝ) (ht : 0 < t) :
    let x := Real.exp (-t)
    let c := fun n : ℕ => Real.sqrt (1 - x^2) * x^n
    HasSum (fun n => c n ^ 2) 1 ∧
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * c n * c (n+1)) (1 / (2 * Real.sinh t)) := by sorry
