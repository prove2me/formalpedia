-- Prove2me | solution 1 for Arxiv2405_00432.orthogonal_states_calibration
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-27T09:23:35.386732+00:00
-- url     : https://prove2.me/submissions/794410f8-87a2-4c2b-a09e-132b8669c036

import Mathlib
import Definitions.hex_ae.hex_09.Def_Arxiv2405_00432_Basic

open Matrix
open Arxiv2405_00432
theorem solution :
    (∀ i : Fin 4, star (orthState i) ⬝ᵥ povmState i = 0) ∧
    (∀ i : Fin 4, outcomeProb i (orthState i) = 0) ∧
    (∀ i j k : Fin 4, j ≠ i → k ≠ i → outcomeProb j (orthState i) = outcomeProb k (orthState i)) := by
  have hA : coefA ^ 2 = 1 / 2 + 1 / (2 * Real.sqrt 3) := by
    unfold coefA; rw [Real.sq_sqrt]; positivity
  have h3 : 1 ≤ Real.sqrt 3 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hB : coefB ^ 2 = 1 / 2 - 1 / (2 * Real.sqrt 3) := by
    unfold coefB; rw [Real.sq_sqrt]
    have : 1 / (2 * Real.sqrt 3) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [orthState, povmState, dotProduct, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]
  · intro i
    fin_cases i <;> simp [outcomeProb, povmOp, orthState, povmState, dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.vecMulVec] <;> ring_nf
  · intro i j k hj hk
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < Real.sqrt 3 := by positivity
    have hab : coefB ^ 2 * coefA ^ 2 * 2 = 1 / 3 := by
      rw [hA, hB]; field_simp; nlinarith [hs]
    have hab2 : coefA ^ 4 * (1 / 2) + coefB ^ 4 * (1 / 2) = 1 / 3 := by
      have e1 : coefA ^ 4 = (coefA ^ 2) ^ 2 := by ring
      have e2 : coefB ^ 4 = (coefB ^ 2) ^ 2 := by ring
      rw [e1, e2, hA, hB]; field_simp; nlinarith [hs]
    have key : ∀ a b : Fin 4, a ≠ b → outcomeProb a (orthState b) = 1 / 3 := by
      intro a b hab'
      fin_cases a <;> fin_cases b <;> simp at hab' <;>
        simp [outcomeProb, povmOp, orthState, povmState, dotProduct, Fin.sum_univ_two,
          Matrix.mulVec, Matrix.vecMulVec] <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf <;>
        linarith [hab, hab2]
    rw [key j i hj, key k i hk]


