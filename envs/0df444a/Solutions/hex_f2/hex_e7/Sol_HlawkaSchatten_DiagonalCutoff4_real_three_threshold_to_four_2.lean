-- Prove2me | solution 2 for HlawkaSchatten.DiagonalCutoff4.real_three_threshold_to_four
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:37:13.503142+00:00
-- url     : https://prove2.me/submissions/da57eda6-9261-463c-a2f0-e373bd2f8761

import Theorems.hex_7e.hex_db.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AllExponents_complex_isLeast
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction


private theorem lpNorm_ofReal_local {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    lpNorm p (fun i ↦ (x i : ℂ)) = lpNorm p x := by
  simp [lpNorm]

private theorem real_of_complex_local {p C : ℝ} {n : ℕ}
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C := by
  intro x y z
  have h := hC (fun i ↦ (x i : ℂ)) (fun i ↦ (y i : ℂ)) (fun i ↦ (z i : ℂ))
  have hadd (u v : Fin n → ℝ) :
      (fun i ↦ (u i : ℂ)) + (fun i ↦ (v i : ℂ)) =
        fun i ↦ ((u + v) i : ℂ) := by ext; simp
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_ofReal_local] using h

private theorem one_le_threshold_local : (1 : ℝ) ≤ Real.log 3 / Real.log (3 / 2) := by
  have hpos : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  apply (le_div_iff₀ hpos).2
  simpa only [one_mul] using (Real.log_le_log (by norm_num : (0 : ℝ) < 3 / 2)
    (by norm_num : (3 / 2 : ℝ) ≤ 3))

theorem solution :
    ∀ p : ℝ, Real.log 3 / Real.log (3 / 2) ≤ p → p ≤ 4 →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro p hp _
  exact real_of_complex_local
    ((HlawkaDiagonal_v1.HlawkaSchatten.AllExponents.complex_isLeast p
      (one_le_threshold_local.trans hp)).1 3)
