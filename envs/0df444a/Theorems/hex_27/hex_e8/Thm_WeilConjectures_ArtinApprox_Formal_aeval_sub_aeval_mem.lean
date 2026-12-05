-- Prove2me | Theorems.hex_27.hex_e8.Thm_WeilConjectures_ArtinApprox_Formal_aeval_sub_aeval_mem
-- name    : WeilConjectures.ArtinApprox.Formal.aeval_sub_aeval_mem
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:32:42.986447+00:00
-- url     : https://prove2.me/theorems/27e8f9ed-f04d-5067-bb19-7b4fe88c6d33
-- title:
--   Polynomial evaluation preserves congruence modulo an ideal
-- statement:
--   Let $R\to S$ be a map of commutative rings, $f\in R[X_i]_{i\in\iota}$ a polynomial, $J\subseteq S$ an ideal and $y,y'\in S^\iota$ with $y_i-y'_i\in J$ for all $i$. Then $f(y)-f(y')\in J$.
-- source:
--   Auxiliary lemma of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open MvPowerSeries
universe u v
variable {ι : Type*} {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]

theorem WeilConjectures.ArtinApprox.Formal.aeval_sub_aeval_mem (f : MvPolynomial ι R) {y y' : ι → S} (J : Ideal S)
    (h : ∀ i, y i - y' i ∈ J) : MvPolynomial.aeval y f - MvPolynomial.aeval y' f ∈ J := by sorry
