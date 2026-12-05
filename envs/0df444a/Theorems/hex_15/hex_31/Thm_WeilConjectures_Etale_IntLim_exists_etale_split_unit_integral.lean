-- Prove2me | Theorems.hex_15.hex_31.Thm_WeilConjectures_Etale_IntLim_exists_etale_split_unit_integral
-- name    : WeilConjectures.Etale.IntLim.exists_etale_split_unit_integral
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:11.675428+00:00
-- url     : https://prove2.me/theorems/15316030-9e6b-5304-a754-a457784fe353
-- title:
--   Splitting étale algebras over an integral algebra after an étale extension of the base
-- statement:
--   Let $A\to B$ be integral, $\Omega$ a separably closed field with an $A$-algebra structure, and for every ideal $q$ of $B$ an étale $B$-algebra $C_q$ with a prime $Q_q$ of $C_q$ over $q$ whenever $q$ is prime. There are an étale $A$-algebra $A'$ with an $A$-algebra map $A'\to\Omega$, primes $q_1,\dots,q_n$ of $B$ and elements $h_1,\dots,h_n$ of $A'\otimes_AB$ with $h_ih_j=0$ for $i\ne j$ and $(h_1,\dots,h_n)=(1)$, together with ring maps $C_{q_i}\to(A'\otimes_AB)[1/h_i]$ compatible with $B$.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 1600000`.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits TensorProduct Polynomial
set_option backward.isDefEq.respectTransparency.types false
universe u v
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.Etale.IntLim.exists_etale_split_unit_integral [Algebra.IsIntegral A B] {Ω : Type v} [Field Ω]
    [IsSepClosed Ω] [Algebra A Ω]
    (C : Ideal B → Type u) [∀ q, CommRing (C q)] [∀ q, Algebra B (C q)]
    [∀ q, Algebra.Etale B (C q)] (Q : ∀ q, Ideal (C q))
    (hQ : ∀ q : Ideal B, q.IsPrime → (Q q).IsPrime ∧ (Q q).comap (algebraMap B (C q)) = q) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A')
      (_ : A' →ₐ[A] Ω) (n : ℕ) (q : Fin n → Ideal B)
      (h : Fin n → A' ⊗[A] B) (σ : ∀ i, C (q i) →+* Localization.Away (h i)),
      (∀ i, (q i).IsPrime) ∧
      (∀ i, (σ i).comp (algebraMap B (C (q i))) = (algebraMap (A' ⊗[A] B) _).comp
        (algebraMap B (A' ⊗[A] B))) ∧
      (∀ i j, i ≠ j → h i * h j = 0) ∧
      Ideal.span (Set.range h) = ⊤ := by sorry
