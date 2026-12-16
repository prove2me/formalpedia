-- Prove2me | Theorems.hex_1c.hex_94.Thm_BurauFaithful_moody_theorem_2_3
-- name    : BurauFaithful.moody_theorem_2_3
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:27:47.399153+00:00
-- url     : https://prove2.me/theorems/1c942b70-dfac-5be4-b40f-defa99c9039c
-- title:
--   Moody's criterion: $\mathbb M_{\Phi\cdot\Gamma}\ne\mathbb M_\Gamma$ implies $\Phi\notin\ker\rho_n$
-- statement:
--   **Theorem 2.3 (Moody).** Let $n\ge 3$ and $\Phi,\Gamma\in B_n$. If the Moody polynomials satisfy
--
--   $$\mathbb M_{\Phi\cdot\Gamma}\;\neq\;\mathbb M_{\Gamma},$$
--
--   then $\Phi$ does not lie in the kernel of the Burau representation: $\rho_n(\Phi)\neq I_n$.
--
--   Here $\mathbb M$ is the [homological Moody polynomial](p2m:definition/af687921-a3bb-5a17-932e-78016b82f3a1), and products of braids are read left to right as in the paper, so that $(\beta)(\Phi\Gamma)=((\beta)\Phi)\Gamma$. This is the obstruction through which the paper proves faithfulness of $\rho_4$ on $\mathrm{Brun}_4$ (Theorem 6.9).
--
--   **Formalization Note** The braid group has $n+3$ strands, so that $n\ge 3$ is built in.
-- source:
--   V. Bharathram, J. S. Birman, T. E. Brendle, The Burau representation of the braid group is faithful for n = 4, arXiv:2607.05283v2 (14 Sep 2026), Section 2, Theorem 2.3 (p. 5)

import Definitions.hex_af.hex_68.Def_BurauFaithful_MoodyPolynomial
set_option autoImplicit false

namespace BurauFaithful

theorem moody_theorem_2_3 (n : ℕ) (Φ Γ : BraidsLinksMCG.ArtinBraidGroup (n + 3))
    (h : moodyPoly n (Φ * Γ) ≠ moodyPoly n Γ) : burauRep (n + 3) Φ ≠ 1 := by sorry

end BurauFaithful
