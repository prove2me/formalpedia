-- Prove2me | solution 1 for InfoCausalityTLM.eq_9_10
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T10:17:35.399992+00:00
-- url     : https://prove2.me/submissions/0209f344-f484-4af4-b185-ad053438fd3e

import Mathlib
import Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box
import Definitions.hex_1a.hex_cd.Def_InfoCausalityTLM_MacroLocal
import Definitions.hex_5c.hex_97.Def_InfoCausalityTLM_BoxP9

open InfoCausalityTLM

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

theorem solution :
    IsNSBox P9 ∧
    (corrA P9 0 = 3 / 5 ∧ corrA P9 1 = 3 / 5 ∧ corrB P9 0 = 1 / 2 ∧ corrB P9 1 = 0 ∧
      corrAB P9 0 0 = 9 / 10 ∧ corrAB P9 1 0 = 9 / 10 ∧
      corrAB P9 0 1 = 2 / 5 ∧ corrAB P9 1 1 = -(2 / 5)) ∧
    (D P9 0 0 = Real.sqrt 3 / 2 ∧ D P9 1 0 = Real.sqrt 3 / 2 ∧
      D P9 0 1 = 1 / 2 ∧ D P9 1 1 = -(1 / 2)) ∧
    Real.arcsin (D P9 0 0) + Real.arcsin (D P9 0 1) + Real.arcsin (D P9 1 0)
      - Real.arcsin (D P9 1 1) = Real.pi ∧
    TLMCriterion P9 ∧
    MacroLocal P9 := by
  have ns : IsNSBox P9 := by
    refine ⟨fun a b x y => ?_, fun x y => ?_, fun a x => ?_, fun b y => ?_⟩
    · fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> norm_num [P9]
    · fin_cases x <;> fin_cases y <;> norm_num [P9, Fin.sum_univ_two]
    · fin_cases a <;> fin_cases x <;> norm_num [P9, Fin.sum_univ_two]
    · fin_cases b <;> fin_cases y <;> norm_num [P9, Fin.sum_univ_two]
  have cs : corrA P9 0 = 3 / 5 ∧ corrA P9 1 = 3 / 5 ∧ corrB P9 0 = 1 / 2 ∧ corrB P9 1 = 0 ∧
      corrAB P9 0 0 = 9 / 10 ∧ corrAB P9 1 0 = 9 / 10 ∧
      corrAB P9 0 1 = 2 / 5 ∧ corrAB P9 1 1 = -(2 / 5) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [corrA, corrB, corrAB, margA, margB, sgn, P9, Fin.sum_univ_two] <;> norm_num
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := cs
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3p : 0 < Real.sqrt 3 := by positivity
  have r1 : Real.sqrt ((1 - (3 / 5 : ℝ) ^ 2) * (1 - (1 / 2 : ℝ) ^ 2)) =
      2 * Real.sqrt 3 / 5 := by
    rw [show (1 - (3 / 5 : ℝ) ^ 2) * (1 - (1 / 2 : ℝ) ^ 2) = (2 * Real.sqrt 3 / 5) ^ 2 by
      nlinarith, Real.sqrt_sq (by positivity)]
  have r2 : Real.sqrt ((1 - (3 / 5 : ℝ) ^ 2) * (1 - (0 : ℝ) ^ 2)) = 4 / 5 := by
    rw [show (1 - (3 / 5 : ℝ) ^ 2) * (1 - (0 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  have d00 : D P9 0 0 = Real.sqrt 3 / 2 := by
    rw [D, h1, h3, h5, r1]; field_simp; nlinarith
  have d10 : D P9 1 0 = Real.sqrt 3 / 2 := by
    rw [D, h2, h3, h6, r1]; field_simp; nlinarith
  have d01 : D P9 0 1 = 1 / 2 := by rw [D, h1, h4, h7, r2]; norm_num
  have d11 : D P9 1 1 = -(1 / 2) := by rw [D, h2, h4, h8, r2]; norm_num
  have a3 : Real.arcsin (Real.sqrt 3 / 2) = Real.pi / 3 := by
    rw [← Real.sin_pi_div_three, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  have a6 : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  have hP : Real.arcsin (D P9 0 0) + Real.arcsin (D P9 0 1) + Real.arcsin (D P9 1 0)
      - Real.arcsin (D P9 1 1) = Real.pi := by
    rw [d00, d01, d10, d11, Real.arcsin_neg, a3, a6]; ring
  refine ⟨ns, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, ⟨d00, d10, d01, d11⟩, hP, ?_, ?_⟩
  · intro x' y'
    have hpi := Real.pi_pos
    fin_cases x' <;> fin_cases y' <;>
      simp [Fin.sum_univ_two, d00, d01, d10, d11, Real.arcsin_neg, a3] <;>
      rw [abs_le] <;> constructor <;> linarith
  · refine ⟨17 / 25, 0, ?_⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [momentMatrix]
    · have : star x ⬝ᵥ (momentMatrix P9 (17 / 25) 0).mulVec x =
          (x 0 + 3 / 5 * x 1 + 3 / 5 * x 2 + 1 / 2 * x 3) ^ 2 +
            16 / 25 * (x 1 + 1 / 2 * x 2 + 15 / 16 * x 3 + 5 / 8 * x 4) ^ 2 +
            12 / 25 * (x 2 + 5 / 8 * x 3 - 5 / 4 * x 4) ^ 2 := by
        simp [momentMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h1, h2, h3, h4, h5, h6,
          h7, h8]
        ring
      rw [this]; positivity
