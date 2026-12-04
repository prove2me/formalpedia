-- Prove2me | solution 1 for PrimeEndings.ZetaBridge.real_char_neg_not_square
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T17:28:00.614488+00:00
-- url     : https://prove2.me/submissions/7a88457b-4c4b-4d93-8dce-a725fa6a5124

import Mathlib
import Theorems.hex_c7.hex_ce.Thm_PrimeEndings_Digits_pow_four_ending
import Theorems.hex_54.hex_62.Thm_PrimeEndings_Digits_primitive_roots_ten

-- Bridge from the last-digit theorems PrimeEndings.Digits.* to Dirichlet characters mod 10.
namespace PrimeEndings.ZetaBridgeLib


theorem natCast_mod_ten (n : ℕ) : ((n % 10 : ℕ) : ZMod 10) = (n : ZMod 10) := ZMod.natCast_mod n 10

theorem char_pow_four (χ : DirichletCharacter ℂ 10) {n : ℕ} (hn : Nat.Coprime n 10) :
    χ (n : ZMod 10) ^ 4 = 1 := by
  rw [← map_pow, ← Nat.cast_pow, ← natCast_mod_ten, PrimeEndings.Digits.pow_four_ending hn]
  simp

theorem char_cofactor_inv (χ : DirichletCharacter ℂ 10) {p : ℕ} (hp : Nat.Coprime p 10) :
    χ ((p ^ 3 : ℕ) : ZMod 10) * χ (p : ZMod 10) = 1 := by
  rw [Nat.cast_pow, map_pow, ← pow_succ]
  exact char_pow_four χ hp

theorem real_char_values (χ : DirichletCharacter ℂ 10) (h2 : χ ^ 2 = 1) (hne : χ ≠ 1) :
    χ 3 = -1 ∧ χ 7 = -1 ∧ χ 9 = 1 := by
  have hsq : χ 3 ^ 2 = 1 := by
    rw [← MulChar.pow_apply' χ two_ne_zero, h2]
    exact MulChar.one_apply (IsUnit.of_mul_eq_one (a := (3 : ZMod 10)) 7 (by decide))
  have h3 : χ 3 = -1 := by
    rcases sq_eq_one_iff.mp hsq with h | h
    · exfalso; apply hne
      refine MulChar.ext fun a => ?_
      have hu : Nat.Coprime (a : ZMod 10).val 10 := (ZMod.isUnit_iff_coprime _ 10).mp (by
        simp)
      obtain ⟨⟨k, -, hk⟩, -⟩ := PrimeEndings.Digits.primitive_roots_ten _ hu
      have : (a : ZMod 10) = 3 ^ k := by
        have := congrArg (fun t : ℕ => (t : ZMod 10)) hk
        simpa [natCast_mod_ten] using this.symm
      rw [MulChar.one_apply_coe, this, map_pow, h, one_pow]
    · exact h
  have h7 : (7 : ZMod 10) = 3 ^ 3 := by decide
  have h9 : (9 : ZMod 10) = 3 ^ 2 := by decide
  refine ⟨h3, ?_, ?_⟩
  · rw [h7, map_pow, h3]; norm_num
  · rw [h9, map_pow, h3]; norm_num

theorem real_char_neg_not_square (χ : DirichletCharacter ℂ 10) (h2 : χ ^ 2 = 1) (n : ℕ)
    (hn : χ (n : ZMod 10) = -1) : ∀ m : ℕ, m * m ≠ n := by
  intro m hm
  subst hm
  rw [Nat.cast_mul, map_mul] at hn
  by_cases hu : IsUnit (m : ZMod 10)
  · have h1 : χ (m : ZMod 10) ^ 2 = 1 := by
      rw [← MulChar.pow_apply' χ two_ne_zero, h2]
      exact MulChar.one_apply hu
    rw [← sq, h1] at hn
    norm_num at hn
  · rw [MulChar.map_nonunit χ hu, mul_zero] at hn
    norm_num at hn

theorem card_chars_mod_ten : Nat.card (DirichletCharacter ℂ 10) = 4 := by
  rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  decide

end PrimeEndings.ZetaBridgeLib

theorem solution (χ : DirichletCharacter ℂ 10) (h2 : χ ^ 2 = 1) (n : ℕ)
    (hn : χ (n : ZMod 10) = -1) : ∀ m : ℕ, m * m ≠ n :=
  PrimeEndings.ZetaBridgeLib.real_char_neg_not_square χ h2 n hn
