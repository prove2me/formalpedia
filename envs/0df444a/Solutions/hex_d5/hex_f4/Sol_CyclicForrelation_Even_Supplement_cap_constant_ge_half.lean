-- Prove2me | solution 1 for CyclicForrelation.Even.Supplement.cap_constant_ge_half
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:42:48.917055+00:00
-- url     : https://prove2.me/submissions/97fa44be-22c7-41a2-b0a6-f3c7074252aa

import Theorems.hex_1b.hex_90.Thm_CyclicForrelation_Even_Supplement_cap_constant_abs

namespace CyclicForrelation.Even.Supplement.Aux_L7h
open CyclicForrelation.Even CyclicForrelation.Even.Supplement

theorem cap_zero : capConstant 0 = 1 := by
  unfold capConstant phaseOracle
  have hx : ∀ x y : Cube 0, x = y := fun x y => Subsingleton.elim x y
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_unique,
    Matrix.diagonal_apply_eq]
  simp [quadraticBit, quadraticExponent, capLast, characterBit, binaryDot, hadamard,
    character, cubeSize, signValue]

end CyclicForrelation.Even.Supplement.Aux_L7h

open CyclicForrelation.Even CyclicForrelation.Even.Supplement

theorem solution (n : ℕ) : 1 / 2 ≤ |capConstant n| := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; rw [CyclicForrelation.Even.Supplement.Aux_L7h.cap_zero]; norm_num
  · rw [cap_constant_abs n h]
    split_ifs
    · exact le_refl _
    · have h2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h0 : 0 < Real.sqrt 2 := by positivity
      rw [div_le_div_iff₀ (by norm_num) h0]; linarith
