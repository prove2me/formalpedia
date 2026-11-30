-- Prove2me | solution 1 for ClassNumberFormula.quadratic_ideal_count_at_prime_pow_of_chi_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T11:27:02.864892+00:00
-- url     : https://prove2.me/submissions/73972706-d375-4710-bbbd-183d16a0fdaa

import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_90.hex_4d.Thm_ClassNumberFormula_chi_eq_one_implies_split
import Theorems.hex_2e.hex_fa.Thm_ClassNumberFormula_ideal_count_norm_prime_pow_of_split

set_option autoImplicit false
set_option linter.unusedVariables false

open NumberField

theorem solution (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (ClassNumberFormula.kroneckerSymbol (discr K) n : ℂ))
    (p : ℕ) (hp : p.Prime) (k : ℕ) (hχp : χ p = 1) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} : ℂ) = (k + 1 : ℂ) := by
  obtain ⟨𝔭, 𝔮, hne, hpI, hqI, hNp, hNq, hfact⟩ :=
    ClassNumberFormula.chi_eq_one_implies_split K hK χ hχ p hp hχp
  exact ClassNumberFormula.ideal_count_norm_prime_pow_of_split K p hp k 𝔭 𝔮 hne hpI hqI hNp hNq hfact
