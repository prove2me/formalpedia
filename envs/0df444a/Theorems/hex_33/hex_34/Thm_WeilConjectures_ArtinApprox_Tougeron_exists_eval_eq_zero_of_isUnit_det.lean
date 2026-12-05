-- Prove2me | Theorems.hex_33.hex_34.Thm_WeilConjectures_ArtinApprox_Tougeron_exists_eval_eq_zero_of_isUnit_det
-- name    : WeilConjectures.ArtinApprox.Tougeron.exists_eval_eq_zero_of_isUnit_det
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:03.037639+00:00
-- url     : https://prove2.me/theorems/33342012-86de-5de1-9d68-e5dd473d95cc
-- title:
--   Multivariate Hensel lemma
-- statement:
--   Let $R$ be a henselian local ring, $g_1,\dots,g_m\in R[u_1,\dots,u_m]$ and $u_0\in R^m$ with $g(u_0)\in\mathfrak m_R$ and $\det(\partial g_a/\partial u_b(u_0))$ a unit. There is $u$ with $g(u)=0$ and $u\equiv u_0$ modulo $\mathfrak m_R$.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemmas 5.10 and 5.11 (Tougeron), pp. 47–48 (Numdam PDF pp. 26–27). G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Proposition 3.2 (Tougeron implicit function theorem, henselian case), p. 35. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open MvPolynomial IsLocalRing
universe u

theorem WeilConjectures.ArtinApprox.Tougeron.exists_eval_eq_zero_of_isUnit_det {R : Type u} [CommRing R] [HenselianLocalRing R] {m : ℕ}
    (g : Fin m → MvPolynomial (Fin m) R) (u₀ : Fin m → R)
    (hg : ∀ a, eval u₀ (g a) ∈ maximalIdeal R)
    (hdet : IsUnit (Matrix.of fun a b : Fin m ↦ eval u₀ (pderiv b (g a))).det) :
    ∃ u : Fin m → R, (∀ a, eval u (g a) = 0) ∧ ∀ b, u b - u₀ b ∈ maximalIdeal R := by sorry
