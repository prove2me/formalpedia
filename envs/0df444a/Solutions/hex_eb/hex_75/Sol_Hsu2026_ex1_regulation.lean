-- Prove2me | solution 1 for Hsu2026.ex1_regulation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T08:33:39.379754+00:00
-- url     : https://prove2.me/submissions/5038fd3a-cb9b-428a-b919-92112f644740

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib
open Hsu2026

lemma ex1_T (μ : Fin 3 → ℝ) (hs : μ 0 + μ 1 + μ 2 = 1) : chainMap ex1Chain μ =
      fun j => ex1Target j + Real.sqrt (μ 2) * (μ 0 - μ 1) * ![1 / 4, 1 / 4, -1 / 2] j := by
  funext j
  have h2 : μ 2 = 1 - μ 0 - μ 1 := by linarith
  fin_cases j <;>
    simp [chainMap, ex1Chain, ex1Mat, ex1Target, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;>
    rw [h2] <;> ring

theorem solution :
    (∀ u v : ℝ, ex1Mat u * ex1Mat v = fun _ j => ex1Target j) ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → IsStochastic (ex1Mat u)) ∧
    (∀ μ, IsProbRow μ → chainMap ex1Chain μ =
      fun j => ex1Target j + Real.sqrt (μ 2) * (μ 0 - μ 1) * ![1 / 4, 1 / 4, -1 / 2] j) ∧
    chainMap ex1Chain ex1Target = ex1Target ∧
    ∀ μ, IsProbRow μ → (chainMap ex1Chain)^[2] μ = ex1Target := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ex1Mat, ex1Target, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · intro u h0 h1
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [ex1Mat] <;> linarith
    · fin_cases i <;> simp [ex1Mat, Fin.sum_univ_three] <;> ring
  · intro μ hμ
    have hs := hμ.2
    simp only [Fin.sum_univ_three] at hs
    exact ex1_T μ hs
  · rw [ex1_T _ (by simp [ex1Target]; norm_num)]
    funext j
    simp [ex1Target]
  · intro μ hμ
    have hs := hμ.2
    simp only [Fin.sum_univ_three] at hs
    rw [Function.iterate_succ_apply, Function.iterate_one, ex1_T μ hs]
    rw [ex1_T _ (by simp [ex1Target]; ring_nf)]
    funext j
    simp [ex1Target]
