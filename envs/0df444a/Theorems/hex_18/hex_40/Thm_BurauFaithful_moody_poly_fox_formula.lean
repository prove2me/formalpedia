-- Prove2me | Theorems.hex_18.hex_40.Thm_BurauFaithful_moody_poly_fox_formula
-- name    : BurauFaithful.moody_poly_fox_formula
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:06:36.420938+00:00
-- url     : https://prove2.me/theorems/1840ce86-f7cf-5ac7-a0a8-af4c268e101d
-- title:
--   Moody polynomial via Fox derivatives of the conjugator of $x_3$
-- statement:
--   Let $m=n+3\ge 3$ and let $B_m$ act on the right of $F_m=\langle x_1,\dots,x_m\rangle$ by Artin's automorphisms, as in `BurauFaithful.burau_eq_fox_jacobian`. Let $\Phi\in B_m$ be a braid that sends the third generator to a conjugate of itself,
--   $$x_3\cdot\Phi=g\,x_3\,g^{-1}\qquad(g\in F_m).$$
--   Geometrically, $\Phi$ fixes the third puncture, and $g$ records the image $\beta=\beta_3^*\Phi$ of the straight arc from the base point $p^*$ to $p_3$. Then the homological Moody polynomial $M(\Phi)=t\,\rho_m(\Phi)_{31}-\rho_m(\Phi)_{32}$ (definition `BurauFaithful_MoodyPolynomial`) is given by the abelianized Fox derivatives of the conjugator:
--   $$M(\Phi)=(1-t)\bigl(t\,D_1(g)-D_2(g)\bigr).$$
--
--   So $M(\Phi)\neq0$ exactly when $t\,D_1(g)-D_2(g)\neq0$. Expanding $g$ as a word, every letter $x_1^{\pm1},x_2^{\pm1}$ contributes a signed monomial $\pm t^{k}$, with $k$ determined by the exponent sum of the preceding prefix. This rewrites Moody's polynomial of Section 2 of the source as an explicit signed sum of monomials attached to the word of $\beta$, and the parity/no-cancellation analysis of Sections 3–4 can be run on that sum.
-- source:
--   Bharathram–Birman–Brendle, The Burau representation of B4 is faithful, arXiv:2607.05283v2, Section 2 (Moody polynomial $M_\Phi$, pp. 4–5, Theorem 2.3) and Section 3 (exponents $k_i$ of the Moody monomials, Lemma 3.1).

import Mathlib
import Definitions.hex_af.hex_68.Def_BurauFaithful_MoodyPolynomial
import Definitions.hex_21.hex_d8.Def_BurauFaithful_FoxCalculus
import Definitions.hex_d8.hex_29.Def_BraidsLinksMCG_ArtinEndo
open BraidsLinksMCG LaurentPolynomial

namespace BurauFaithful

theorem moody_poly_fox_formula (n : ℕ)
    (R : ArtinBraidGroup (n + 3) →* (Monoid.End (FreeGroup (Fin (n + 3))))ᵐᵒᵖ)
    (hR : ∀ i : Fin (n + 3 - 1), (R (sigma i)).unop = artinEndo (n + 3) i)
    (Φ : ArtinBraidGroup (n + 3)) (g : FreeGroup (Fin (n + 3)))
    (hg : (R Φ).unop (FreeGroup.of 2) = g * FreeGroup.of 2 * g⁻¹) :
    moodyPoly n Φ = (1 - T 1) * (T 1 * foxAb (n + 3) 0 g - foxAb (n + 3) 1 g) := by sorry

end BurauFaithful
