-- Prove2me | Theorems.hex_26.hex_4b.Thm_WeilConjectures_Etale_exists_away_of_unique_point
-- name    : WeilConjectures.Etale.exists_away_of_unique_point
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:02.792714+00:00
-- url     : https://prove2.me/theorems/264be68b-7951-5bf2-b7b0-60e09b1acfe6
-- title:
--   A finite étale algebra with a unique geometric point is trivial after inverting an element
-- statement:
--   Let $R\to T$ be finite étale (universe $u$), $\Omega$ an algebraically closed $R$-algebra and $\mu_0:T\to\Omega$ the unique $R$-algebra map. There is $a\in R$ with nonzero image in $\Omega$ such that $a\,t$ lies in the image of $R$ for every $t\in T$ and every $c\in R$ vanishing in $T$ is killed by a power of $a$; hence $R[1/a]\to T[1/a]$ is an isomorphism.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 1600000`.
-- source:
--   Stacks Project, chapter Étale Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 18.3 (tag 04HN): a finite étale morphism splits into a disjoint union of isomorphisms over an étale neighbourhood, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open TensorProduct
universe u
variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T] [Module.Finite R T]
  [Algebra.Etale R T] {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem WeilConjectures.Etale.exists_away_of_unique_point (μ₀ : T →ₐ[R] Ω) (huniq : ∀ μ : T →ₐ[R] Ω, μ = μ₀) :
    ∃ a : R, algebraMap R Ω a ≠ 0 ∧ (∀ t : T, ∃ c : R, a • t = algebraMap R T c) ∧
      (∀ c : R, algebraMap R T c = 0 → ∃ n : ℕ, a ^ n * c = 0) := by sorry
