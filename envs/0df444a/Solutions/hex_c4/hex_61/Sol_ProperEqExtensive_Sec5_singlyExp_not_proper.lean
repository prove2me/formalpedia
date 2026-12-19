-- Prove2me | solution 1 for ProperEqExtensive.Sec5.singlyExp_not_proper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:55:33.164241+00:00
-- url     : https://prove2.me/submissions/7f3af319-5ed7-4bf0-b6b6-af25816c738f

import Mathlib
import Definitions.hex_86.hex_42.Def_ProperEqExtensive_Hard
import Theorems.hex_cf.hex_bc.Thm_ProperEqExtensive_Sec3_doubly_exp_example

namespace ProperEqExtensive.Sec5

open ProperEqExtensive

theorem singlyExp_not_proper' (d p : ℕ) (hd : d + p * (d + 1) < 2 ^ d) :
    (∀ i j : Fin (d + 1), -(2 : ℝ) ^ (i : ℕ) < -(2 : ℝ) ^ (j : ℕ) →
        ((1 / 2 : ℝ) ^ p) ^ ((i : ℕ) + 1) ≤ (1 / 2 : ℝ) ^ p * ((1 / 2 : ℝ) ^ p) ^ ((j : ℕ) + 1)) ∧
      ¬ IsEpsProperBRVert (Finset.univ.image (fun b : Fin (d + 1) → Bool => hcVec b))
        (fun i => -(2 : ℝ) ^ (i : ℕ)) (1 / 2) (fun i => ((1 / 2 : ℝ) ^ p) ^ ((i : ℕ) + 1)) := by
  have he0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
  have he1 : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨fun i j hij => ?_, fun h => ?_⟩
  · have h1 : (2 : ℝ) ^ (j : ℕ) < (2 : ℝ) ^ (i : ℕ) := by linarith
    have h2 : (j : ℕ) < (i : ℕ) := (pow_lt_pow_iff_right₀ (by norm_num)).1 h1
    rw [← pow_succ']
    exact pow_le_pow_of_le_one he0 he1 (by omega)
  · have hb := (Sec3.doubly_exp_example d _ h).2
    simp only [Fin.val_last] at hb
    rw [← pow_mul] at hb
    have hlt : (2 : ℝ) ^ d / (2 : ℝ) ^ (2 ^ d) < (1 / 2 : ℝ) ^ (p * (d + 1)) := by
      rw [one_div_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_lt_pow_right₀ (by norm_num) hd
    linarith

end ProperEqExtensive.Sec5

open ProperEqExtensive in
theorem solution (d p : ℕ) (hd : d + p * (d + 1) < 2 ^ d) :
    (∀ i j : Fin (d + 1), -(2 : ℝ) ^ (i : ℕ) < -(2 : ℝ) ^ (j : ℕ) →
        ((1 / 2 : ℝ) ^ p) ^ ((i : ℕ) + 1) ≤ (1 / 2 : ℝ) ^ p * ((1 / 2 : ℝ) ^ p) ^ ((j : ℕ) + 1)) ∧
      ¬ IsEpsProperBRVert (Finset.univ.image (fun b : Fin (d + 1) → Bool => hcVec b))
        (fun i => -(2 : ℝ) ^ (i : ℕ)) (1 / 2) (fun i => ((1 / 2 : ℝ) ^ p) ^ ((i : ℕ) + 1)) :=
  ProperEqExtensive.Sec5.singlyExp_not_proper' d p hd
