-- Prove2me | Theorems.hex_1a.hex_f2.Thm_BurauFaithful_moody_corollary_2_4
-- name    : BurauFaithful.moody_corollary_2_4
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:28:12.397477+00:00
-- url     : https://prove2.me/theorems/1af28b39-9b19-585e-b129-d2c355719e46
-- title:
--   A nonzero Moody polynomial obstructs the Burau kernel
-- statement:
--   **Corollary 2.4.** Let $n\ge 3$ and $\Phi\in B_n$. If the Moody polynomial is nonzero,
--
--   $$\mathbb M_\Phi\neq 0,$$
--
--   then $\rho_n(\Phi)\neq I_n$.
--
--   This is the special case $\Gamma=1$ of Moody's criterion: the arc $\beta^*_3$ is disjoint from $\alpha$, so $\mathbb M_1=0$. Here $\mathbb M$ is the [homological Moody polynomial](p2m:definition/af687921-a3bb-5a17-932e-78016b82f3a1).
-- source:
--   V. Bharathram, J. S. Birman, T. E. Brendle, The Burau representation of the braid group is faithful for n = 4, arXiv:2607.05283v2 (14 Sep 2026), Section 2, Corollary 2.4 (p. 5)

import Definitions.hex_af.hex_68.Def_BurauFaithful_MoodyPolynomial
set_option autoImplicit false

namespace BurauFaithful

theorem moody_corollary_2_4 (n : ℕ) (Φ : BraidsLinksMCG.ArtinBraidGroup (n + 3))
    (h : moodyPoly n Φ ≠ 0) : burauRep (n + 3) Φ ≠ 1 := by sorry

end BurauFaithful
