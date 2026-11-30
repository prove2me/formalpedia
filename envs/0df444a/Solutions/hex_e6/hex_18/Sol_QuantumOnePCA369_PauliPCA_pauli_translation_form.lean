-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.pauli_translation_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:23:18.296352+00:00
-- url     : https://prove2.me/submissions/1b5625a1-b9e6-42df-b1fc-c18bfbc355f6

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Theorems.hex_fd.hex_a2.Thm_QuantumOnePCA369_PauliPCA_pauli_signed_permutation_expansion
open Matrix
namespace QuantumOnePCA369.PauliPCA.TCaux
open QuantumOnePCA369.PauliPCA
lemma bits_add_self {n : ℕ} (x : Bits n) : x + x = 0 := by
  funext i; exact CharTwo.add_self_eq_zero (x i)
lemma pauli_x0_apply {n : ℕ} (x : Bits n) (v : Bits n → ℂ) (w : Bits n) :
    (pauli x 0 *ᵥ v) w = v (w + x) := by
  rw [pauli_signed_permutation_expansion x 0]
  have hd4 : dot4 x 0 = 0 := by simp [dot4]
  have hd2 : ∀ y : Bits n, dot2 0 y = 0 := by intro y; simp [dot2]
  simp only [hd4, hd2]
  have h1 : iPow 0 * sgn 0 = 1 := by simp [iPow, sgn]
  simp only [h1, one_smul]
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  have hterm : ∀ y : Bits n, (vecMulVec (Pi.single (y + x) (1 : ℂ)) (Pi.single y 1) *ᵥ v) w =
      if y = w + x then v (w + x) else 0 := by
    intro y
    rw [vecMulVec_mulVec]
    simp only [Pi.smul_apply, Pi.single_apply]
    have hdot : (Pi.single y (1 : ℂ) : Bits n → ℂ) ⬝ᵥ v = v y := by
      simp [dotProduct, Pi.single_apply]
    rw [hdot]
    by_cases h : y = w + x
    · subst h
      simp [add_assoc, bits_add_self]
    · have : w ≠ y + x := by
        intro h'; apply h; rw [h', add_assoc, bits_add_self, add_zero]
      simp [h, this]
  simp only [hterm]
  simp
theorem translation_form {n : ℕ} (u v : Bits n → ℂ) (x : Bits n) :
    star u ⬝ᵥ (pauli x 0 *ᵥ v) = ∑ y, star (u (y + x)) * v y := by
  simp only [dotProduct, Pi.star_apply, pauli_x0_apply]
  exact Fintype.sum_equiv (Equiv.addRight x) _ _ (fun w => by
    simp [Equiv.coe_addRight, add_assoc, bits_add_self])
end QuantumOnePCA369.PauliPCA.TCaux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {n : ℕ} (u v : Bits n → ℂ) (x : Bits n), star u ⬝ᵥ (pauli x 0 *ᵥ v) = ∑ y : Bits n, star (u (y + x)) * v y := by
  intro n u v x
  exact QuantumOnePCA369.PauliPCA.TCaux.translation_form u v x
