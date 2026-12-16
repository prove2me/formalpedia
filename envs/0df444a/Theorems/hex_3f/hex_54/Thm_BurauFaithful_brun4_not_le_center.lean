-- Prove2me | Theorems.hex_3f.hex_54.Thm_BurauFaithful_brun4_not_le_center
-- name    : BurauFaithful.brun4_not_le_center
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T20:20:48.414504+00:00
-- url     : https://prove2.me/theorems/3f54f214-134f-5cff-b3a4-7b480bfd44ea
-- title:
--   $\mathrm{Brun}_4$ is not contained in the centre of $B_4$
-- statement:
--   The Brunnian subgroup $\mathrm{Brun}_4 = K_1\cap K_2\cap K_3\cap K_4$ of the braid group $B_4$ is not contained in the centre:
--
--   $$\mathrm{Brun}_4 \not\le Z(B_4).$$
--
--   Here $K_i$ is the point-pushing subgroup for the $i$-th marked point, and $\mathrm{Brun}_4$ is as in [the Brun₄ definition](p2m:definition/123a031d-7081-5633-a372-0e4dc4c53675). In particular $\mathrm{Brun}_4$ is nontrivial. The paper exhibits an explicit nontrivial Brunnian $4$-braid (Figure 1.1).
--
--   Together with the normality of $\mathrm{Brun}_4$, this is the hypothesis Long's criterion needs to reduce faithfulness of $\rho_4$ on $B_4$ to faithfulness on $\mathrm{Brun}_4$ (Proposition 1.2 of the paper).
-- source:
--   V. Bharathram, J. S. Birman, T. E. Brendle, The Burau representation of the braid group is faithful for n = 4, arXiv:2607.05283v2 (14 Sep 2026), Section 1, Proposition 1.2 and its proof (Brun_4 nontrivial, Figure 1.1; hypotheses of Long's theorem [Lon86, Theorem 2.2])

import Definitions.hex_12.hex_3a.Def_BurauFaithful_Brunnian4
set_option autoImplicit false

namespace BurauFaithful

theorem brun4_not_le_center :
    ¬ brun4 ≤ Subgroup.center (BraidsLinksMCG.ArtinBraidGroup 4) := by sorry

end BurauFaithful
