-- Prove2me | solution 1 for ClassNumberFormula.quadratic_ideal_count_at_prime_pow_of_dvd_discr
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T14:03:17.054071+00:00
-- url     : https://prove2.me/submissions/783845a8-325b-41b0-b2eb-0560778a0696

import Mathlib.NumberTheory.NumberField.Basic
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_6d.hex_e0.Thm_ClassNumberFormula_dvd_discr_implies_ramified
import Theorems.hex_dc.hex_75.Thm_ClassNumberFormula_ideal_count_norm_prime_pow_of_ramified

set_option autoImplicit false
set_option linter.unusedVariables false

open NumberField

/-- Reduce unique-norm count above a discriminant prime to ramification + local count. -/
theorem solution (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2)
    (p : ℕ) (hp : p.Prime) (k : ℕ) (hdvd : (p : ℤ) ∣ discr K) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} : ℂ) = 1 := by
  obtain ⟨𝔭, hpI, hN, hfact⟩ :=
    ClassNumberFormula.dvd_discr_implies_ramified K hK p hp hdvd
  exact ClassNumberFormula.ideal_count_norm_prime_pow_of_ramified K p hp k 𝔭 hpI hN hfact
