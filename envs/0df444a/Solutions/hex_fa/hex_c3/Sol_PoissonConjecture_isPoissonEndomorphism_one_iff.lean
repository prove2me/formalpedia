-- Prove2me | solution 1 for PoissonConjecture.isPoissonEndomorphism_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-15T21:01:23.766535+00:00
-- url     : https://prove2.me/submissions/ab1251b7-9b07-4236-938b-375ee1af70ab

import Mathlib
import Definitions.hex_95.hex_7b.Def_Poisson_Defs
open PoissonConjecture
open MvPolynomial
variable {K : Type*} [Field K]
theorem solution
    (φ : MvPolynomial (Fin 1 ⊕ Fin 1) K →ₐ[K] MvPolynomial (Fin 1 ⊕ Fin 1) K) :
    IsPoissonEndomorphism φ ↔
      poissonBracket (φ (X (Sum.inl 0))) (φ (X (Sum.inr 0))) = 1 := by
  have hanti : ∀ f g : MvPolynomial (Fin 1 ⊕ Fin 1) K,
      poissonBracket f g = -poissonBracket g f := by
    intro f g
    simp only [poissonBracket, Fin.sum_univ_one]
    ring
  have hself : ∀ f : MvPolynomial (Fin 1 ⊕ Fin 1) K, poissonBracket f f = 0 := by
    intro f
    simp only [poissonBracket, Fin.sum_univ_one]
    ring
  have hxy : poissonBracket (X (Sum.inl 0) : MvPolynomial (Fin 1 ⊕ Fin 1) K)
      (X (Sum.inr 0)) = 1 := by
    simp [poissonBracket, pderiv_X, Pi.single_apply]
  constructor
  · intro h
    rw [h (Sum.inl 0) (Sum.inr 0), hxy]
  · intro h v w
    rcases v with i | i <;> rcases w with j | j <;> fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, hself]
    · rw [h, hxy]
    · rw [hanti, h, hanti, hxy]

