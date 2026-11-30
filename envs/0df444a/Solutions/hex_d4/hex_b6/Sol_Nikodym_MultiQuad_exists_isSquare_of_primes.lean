-- Prove2me | solution 1 for Nikodym.MultiQuad.exists_isSquare_of_primes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:12:09.275511+00:00
-- url     : https://prove2.me/submissions/7d65c574-649c-4813-937e-3699a53321b4

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Theorems.hex_b5.hex_0b.Thm_Nikodym_MultiQuad_natCast_ne_zero_of_lt_card

set_option autoImplicit true
open MvPolynomial
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) (hodd : Odd (Fintype.card F)) {ℓ ℓ' : ℕ}
    (hℓ : ℓ.Prime) (hℓ' : ℓ'.Prime) (h1 : ℓ < Fintype.card F)
    (h2 : ℓ' < Fintype.card F) :
    IsSquare (ℓ : F) ∨ IsSquare (ℓ' : F) ∨ IsSquare ((ℓ * ℓ' : ℕ) : F) := by
  classical
  have hℓ0 : (ℓ : F) ≠ 0 := natCast_ne_zero_of_lt_card hp hℓ h1
  have hℓ'0 : (ℓ' : F) ≠ 0 := natCast_ne_zero_of_lt_card hp hℓ' h2
  have _hne2 : ringChar F ≠ 2 := by
    intro hchar2
    have : Fintype.card F % 2 = 0 := FiniteField.even_card_of_char_two hchar2
    rw [Nat.odd_iff] at hodd
    omega
  have hprod0 : ((ℓ : F) * (ℓ' : F)) ≠ 0 := mul_ne_zero hℓ0 hℓ'0
  rcases quadraticChar_dichotomy hℓ0 with hχ | hχ
  · exact Or.inl ((quadraticChar_one_iff_isSquare hℓ0).mp hχ)
  · rcases quadraticChar_dichotomy hℓ'0 with hχ' | hχ'
    · exact Or.inr (Or.inl ((quadraticChar_one_iff_isSquare hℓ'0).mp hχ'))
    · refine Or.inr (Or.inr ?_)
      have hχprod : quadraticChar F ((ℓ : F) * (ℓ' : F)) = 1 := by
        rw [map_mul, hχ, hχ']
        norm_num
      rw [Nat.cast_mul]
      exact (quadraticChar_one_iff_isSquare hprod0).mp hχprod
end Nikodym.MultiQuad
