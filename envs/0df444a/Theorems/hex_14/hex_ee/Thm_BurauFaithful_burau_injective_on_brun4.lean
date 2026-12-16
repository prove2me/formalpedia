-- Prove2me | Theorems.hex_14.hex_ee.Thm_BurauFaithful_burau_injective_on_brun4
-- name    : BurauFaithful.burau_injective_on_brun4
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T20:20:56.85012+00:00
-- url     : https://prove2.me/theorems/14ee9008-3301-5e56-9247-aae0f0c937a4
-- title:
--   The Burau representation $\rho_4$ is faithful on $\mathrm{Brun}_4$
-- statement:
--   **Theorem 6.9 of Bharathram–Birman–Brendle.** The unreduced Burau representation $\rho_4 : B_4 \to \mathrm{GL}_4(\mathbb{Z}[t,t^{-1}])$ is faithful on the Brunnian subgroup: for every $\Phi\in\mathrm{Brun}_4$,
--
--   $$\rho_4(\Phi) = I_4 \;\Longrightarrow\; \Phi = 1 .$$
--
--   Here $\mathrm{Brun}_4 = K_1\cap K_2\cap K_3\cap K_4$ is the intersection of the four point-pushing subgroups of $B_4$, the kernels of the Birman exact sequence obtained by forgetting one marked point. It is defined in [the Brun₄ definition](p2m:definition/123a031d-7081-5633-a372-0e4dc4c53675) as the intersection of all conjugates of $K_4 = \langle A_{14},A_{24},A_{34}\rangle$. $\rho_4$ sends $\sigma_i$ to the identity matrix altered in rows and columns $i,i+1$ by the block $\begin{pmatrix}1-t&t\\1&0\end{pmatrix}$.
--
--   This is the core of the paper. $\mathrm{Brun}_4$ is normal, nontrivial and noncentral in $B_4$, so by Long's criterion (Proposition 1.2 of the paper) this theorem implies that $\rho_4$ is faithful on all of $B_4$.
--
--   **Formalization Note** Unlike the earlier node `burau_faithful_on_brun4`, the subgroup here is the fixed, defined subgroup `brun4`, not a universally quantified parameter.
-- source:
--   V. Bharathram, J. S. Birman, T. E. Brendle, The Burau representation of the braid group is faithful for n = 4, arXiv:2607.05283v2 (14 Sep 2026), Section 6.4, Theorem 6.9

import Definitions.hex_f4.hex_8b.Def_BurauFaithful_UnreducedBurau
import Definitions.hex_12.hex_3a.Def_BurauFaithful_Brunnian4
set_option autoImplicit false

namespace BurauFaithful

theorem burau_injective_on_brun4 :
    ∀ x ∈ brun4, burauRep 4 x = 1 → x = 1 := by sorry

end BurauFaithful
