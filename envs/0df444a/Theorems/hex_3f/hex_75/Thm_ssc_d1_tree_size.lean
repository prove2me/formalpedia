-- Prove2me | Theorems.hex_3f.hex_75.Thm_ssc_d1_tree_size
-- name    : ssc_d1_tree_size
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:21.438166+00:00
-- url     : https://prove2.me/theorems/3f75c252-5c88-58f5-80fc-7dbf5fc0bc01
-- title:
--   The geometrically decreasing branching exponents sum over the contraction recursion
-- statement:
--   If the number of calls grows per level by at most a fixed polynomial factor B times the exponential of a geometrically decreasing exponent X times rho to the depth, the total number of calls through depth d is at most (d+1) times B to that depth times exp(X/(1-rho)). This bound applies with rho equal to the square root of two divided by eight.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Section D.4.7, geometric bound on recursion size. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

theorem ssc_d1_tree_size (B X ρ : ℝ) (hB : 1 ≤ B) (hX : 0 ≤ X) (hρ : 0 ≤ ρ) (small : ρ < 1)
    (width : ℕ → ℕ) (root : width 0 = 1)
    (branches : ∀ d, (width (d+1):ℝ) ≤ (width d:ℝ)*B*Real.exp (X*ρ^d)) (depth : ℕ) :
    (((Finset.range (depth+1)).sum width : ℕ) : ℝ) ≤
      ((depth:ℝ)+1) * B^depth * Real.exp (X/(1-ρ)) := by sorry
