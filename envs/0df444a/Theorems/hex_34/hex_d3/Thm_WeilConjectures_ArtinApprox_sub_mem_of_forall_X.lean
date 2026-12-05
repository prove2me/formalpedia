-- Prove2me | Theorems.hex_34.hex_d3.Thm_WeilConjectures_ArtinApprox_sub_mem_of_forall_X
-- name    : WeilConjectures.ArtinApprox.sub_mem_of_forall_X
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:37:44.477842+00:00
-- url     : https://prove2.me/theorems/34d3ea01-97e5-44e4-b38c-07b7b1d03b2d
-- title:
--   Two algebra maps from a polynomial ring congruent on the variables are congruent everywhere
-- statement:
--   Let $R\to S$ be a map of commutative rings, $J\subseteq S$ an ideal and $\alpha,\beta:R[X_i]_{i\in\sigma}\to S$ two $R$-algebra maps with $\alpha(X_i)-\beta(X_i)\in J$ for all $i$. Then $\alpha(p)-\beta(p)\in J$ for every polynomial $p$.
-- source:
--   Auxiliary lemma of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open IsLocalRing MvPolynomial
universe u v
variable {A : Type u} [CommRing A]

theorem WeilConjectures.ArtinApprox.sub_mem_of_forall_X {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {σ : Type*}
    (α β : MvPolynomial σ R →ₐ[R] S) (J : Ideal S) (h : ∀ i, α (X i) - β (X i) ∈ J)
    (p : MvPolynomial σ R) : α p - β p ∈ J := by sorry
