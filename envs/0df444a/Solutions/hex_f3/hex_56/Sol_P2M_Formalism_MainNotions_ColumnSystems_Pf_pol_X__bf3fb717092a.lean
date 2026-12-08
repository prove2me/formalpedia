-- Prove2me | solution 1 for P2M_Formalism_MainNotions_ColumnSystems_Pf_pol_X__bf3fb717092a
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:49:56.714254+00:00
-- url     : https://prove2.me/submissions/69b5c6b2-b583-4999-981c-d582439b98b6

import Mathlib.RingTheory.MvPolynomial.Basic

set_option autoImplicit false
noncomputable section
open MvPolynomial
variable {K : Type} [CommRing K] {ι : Type} {n : ℕ}

theorem solution [DecidableEq ι] [Nontrivial K] (a : ι) (c : Fin n) :
    (X (a, c) : MvPolynomial (ι × Fin n) K) ∈
      MvPolynomial.restrictSupport K {m | ∀ i, ∑ j : Fin n, m (i, j) = if i = a then 1 else 0} := by
  change MvPolynomial.monomial (Finsupp.single (a, c) 1) (1 : K) ∈ _
  rw [MvPolynomial.monomial_mem_restrictSupport]
  left
  intro i
  by_cases hi : i = a
  · subst i
    simp [Finsupp.single_apply]
  · simp [Prod.mk.injEq, hi]

#print axioms solution
