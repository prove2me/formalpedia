-- Prove2me | solution 1 for AirrW2CubeIncreasingMix.dirichletA_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:54:21.756596+00:00
-- url     : https://prove2.me/submissions/c550426d-3a4f-44eb-afc0-2b983ec9a6d5

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_7a.hex_9c.Def_AirrW2CubeIncreasingMix

open Finset
open AirrW2CubeIncreasingMix

theorem solution {n : ℕ} (hn : 1 ≤ n) (A : Finset (CubePoint n))
    (f : CubePoint n → ℝ) : 0 ≤ dirichletA A f := by
  unfold dirichletA
  apply div_nonneg
  · apply Finset.sum_nonneg; intro x _
    apply Finset.sum_nonneg; intro y _
    by_cases hxy : x = y
    · subst hxy; simp
    · apply mul_nonneg
      · unfold glauberP
        simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte]
        apply div_nonneg (Nat.cast_nonneg _)
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        linarith
      · exact sq_nonneg _
  · positivity
