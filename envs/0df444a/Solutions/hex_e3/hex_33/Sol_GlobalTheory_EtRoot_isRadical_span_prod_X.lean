-- Prove2me | solution 1 for GlobalTheory.EtRoot.isRadical_span_prod_X
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:48:08.20568+00:00
-- url     : https://prove2.me/submissions/bd17480c-46e6-41b5-a74a-20e16f930393

import Mathlib
set_option maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open MvPolynomial

theorem solution {K : Type} [Field K] {n : ℕ} (S : Finset (Fin n)) :
    (Ideal.span {∏ j ∈ S, (X j : MvPolynomial (Fin n) K)}).IsRadical := by
  classical
  have hprime : ∀ j : Fin n, Prime (X j : MvPolynomial (Fin n) K) := fun j => MvPolynomial.X_prime
  have hsf : Squarefree (∏ j ∈ S, (X j : MvPolynomial (Fin n) K)) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
    · intro i hi j hj hij
      show IsRelPrime (X i : MvPolynomial (Fin n) K) (X j)
      rw [(hprime i).irreducible.isRelPrime_iff_not_dvd]
      intro hd
      have := map_dvd (MvPolynomial.eval (fun k : Fin n => if k = i then (0 : K) else 1)) hd
      simp at this
      exact hij this.symm
    · intro j _
      exact (hprime j).irreducible.squarefree
  exact (isRadical_iff_span_singleton.1 hsf.isRadical)

