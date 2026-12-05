-- Prove2me | Theorems.hex_23.hex_97.Thm_WeilConjectures_ArtinApprox_exists_approx_of_etale
-- name    : WeilConjectures.ArtinApprox.exists_approx_of_etale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:25.738332+00:00
-- url     : https://prove2.me/theorems/2397b248-0f40-50bb-bbe9-37057fb91835
-- title:
--   Approximation for systems with coefficients in an étale algebra
-- statement:
--   Let $R$ be a henselian local $A$-algebra with `APIdealBaseCoeffs A R`, $B'$ an étale $A$-algebra with an $A$-algebra map $\varphi':B'\to R$, and $g$ a finite system over $B'$ with a solution $\hat y$ in $\hat R$ (after $\varphi'$). For every $c$ there is a solution $y\in R^N$ with $y\equiv\hat y$ modulo $\mathfrak m_R^c\hat R$.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.2, p. 44 (Numdam PDF p. 23). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f0.hex_d6.Def_WeilConjectures_ArtinApprox_PolyCoeffs

open WeilConjectures
open WeilConjectures.ArtinApprox
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits IsLocalRing MvPolynomial
universe u v w
variable {A : Type u} [CommRing A] {R : Type u} [CommRing R] [HenselianLocalRing R] [Algebra A R]
local notation "R̂" => AdicCompletion (maximalIdeal R) R
variable {ι : Type w} {B : ι → Type u} [∀ j, CommRing (B j)] [∀ j, Algebra A (B j)]
  [∀ j, Algebra.Etale A (B j)] (φ : ∀ j, B j →ₐ[A] R)
variable {φ}

theorem WeilConjectures.ArtinApprox.exists_approx_of_etale (hA : APIdealBaseCoeffs A R) {B' : Type u} [CommRing B']
    [Algebra A B'] [Algebra.Etale A B'] (φ' : B' →ₐ[A] R) {N r : ℕ}
    (g : Fin r → MvPolynomial (Fin N) B') (ŷ : Fin N → R̂)
    (hg : ∀ i, aeval ŷ ((g i).map (φ' : B' →+* R)) = 0) (c : ℕ) :
    ∃ y : Fin N → R, (∀ i, aeval y ((g i).map (φ' : B' →+* R)) = 0) ∧
      ∀ j, algebraMap R R̂ (y j) - ŷ j ∈ (maximalIdeal R ^ c).map (algebraMap R R̂) := by sorry
