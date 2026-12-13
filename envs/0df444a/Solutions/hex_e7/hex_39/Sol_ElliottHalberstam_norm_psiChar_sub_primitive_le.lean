-- Prove2me | solution 1 for ElliottHalberstam.norm_psiChar_sub_primitive_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:12:01.643474+00:00
-- url     : https://prove2.me/submissions/668d28e7-a59c-4b86-b3e7-d4379a59247d

import Mathlib
import Definitions.hex_7c.hex_7d.Def_EH_CharacterExpansion

open Finset ArithmeticFunction
open ElliottHalberstam
theorem solution {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ‖psiChar x χ - psiChar x χ.primitiveCharacter‖ ≤
      ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n := by
  rw [psiChar, psiChar, ← sum_sub_distrib, sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
  by_cases hn : Nat.Coprime n q
  · have h : χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod q) := by
      have := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ))
        (Nat.isCoprime_iff_coprime.2 hn)
      simpa using this
    simp [hn, h]
  · have h0 : χ (n : ZMod q) = 0 := by
      have := (χ.apply_eq_zero_iff (n : ℤ)).2 (fun h ↦ hn (Nat.isCoprime_iff_coprime.1 h))
      simpa using this
    rw [if_pos hn, h0, mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (DirichletCharacter.norm_le_one _ _)
