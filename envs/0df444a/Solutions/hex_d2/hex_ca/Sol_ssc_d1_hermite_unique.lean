-- Prove2me | solution 1 for ssc_d1_hermite_unique
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:35.893766+00:00
-- url     : https://prove2.me/submissions/5a621118-5429-494a-9dda-66920c1fcbc9

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas


theorem solution {R : Type} [CommRing R] [Nontrivial R] (nodes : Finset R) (order : R → ℕ)
    (F G : Polynomial R)
    (units : ∀ a ∈ nodes, ∀ b ∈ nodes, a ≠ b → IsUnit (a-b))
    (degF : F.natDegree < nodes.sum order) (degG : G.natDegree < nodes.sum order)
    (jets : ∀ a ∈ nodes, (Polynomial.X - Polynomial.C a)^(order a) ∣ F-G) : F = G := by
  classical
  let factor := fun a => (Polynomial.X - Polynomial.C a)^(order a)
  let modulus := nodes.prod factor
  have monic (a : R) : (factor a).Monic := (Polynomial.monic_X_sub_C a).pow _
  have allMonic : modulus.Monic := Polynomial.monic_prod_of_monic _ _ (fun a _ => monic a)
  have divides : modulus ∣ F-G := Finset.prod_dvd_of_coprime
    (fun a ha b hb hh => (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (units a ha b hb hh)).pow) jets
  have deg : modulus.natDegree = nodes.sum order := by
    dsimp [modulus]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => monic a)]
    apply Finset.sum_congr rfl
    intro a _
    simp [factor, (Polynomial.monic_X_sub_C a).natDegree_pow, Polynomial.natDegree_X_sub_C]
  by_contra h
  have nonzero : F-G ≠ 0 := sub_ne_zero.mpr h
  obtain ⟨Q,hQ⟩ := divides
  have nz : Q ≠ 0 := fun e => nonzero (by simp [hQ,e])
  have low := Polynomial.natDegree_sub_le F G
  have high : (F-G).natDegree = nodes.sum order + Q.natDegree := by
    rw [hQ, allMonic.natDegree_mul' nz, deg]
  omega
