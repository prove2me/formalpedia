-- Prove2me | solution 1 for ClassNumberFormula.quadratic_ideal_count_eq_sum_chi
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T10:11:39.209802+00:00
-- url     : https://prove2.me/submissions/bcb67635-f7ac-43d9-99c2-9cd9ad1d8d1d

import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_1d.hex_7f.Thm_ClassNumberFormula_quadratic_ideal_count_at_prime_pow
import Theorems.hex_86.hex_cd.Thm_ClassNumberFormula_ideal_count_mul_of_coprime
import Theorems.hex_37.hex_6c.Thm_ClassNumberFormula_ideal_count_from_local_mul

set_option autoImplicit false
set_option linter.unusedVariables false

open NumberField

theorem solution (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (ClassNumberFormula.kroneckerSymbol (discr K) n : ℂ))
    {n : ℕ} (hn : n ≠ 0) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) =
      ∑ d ∈ n.divisors, χ d := by
  refine ClassNumberFormula.ideal_count_from_local_mul K χ hn
    (fun {m n} hm hn hmn => ClassNumberFormula.ideal_count_mul_of_coprime K hm hn hmn)
    (fun p hp k => ClassNumberFormula.quadratic_ideal_count_at_prime_pow K hK χ hχ p hp k)
