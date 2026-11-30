-- Prove2me | Theorems.hex_2a.hex_19.Thm_WildeQIT_PinskerRefined_mutualInfo_swap
-- name    : WildeQIT.PinskerRefined.mutualInfo_swap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:55:34.645238+00:00
-- url     : https://prove2.me/theorems/2a1981e3-39be-45dc-b9ec-920fee059741
-- title:
--   Symmetry of mutual information $I(X;Y)=I(Y;X)$
-- statement:
--   Let $X$ and $Y$ be discrete random variables on finite alphabets with joint distribution $p_{XY}$, and let $p_{YX}(y,x)=p_{XY}(x,y)$ be the joint distribution of the pair with its components exchanged. Then
--
--   $$
--   I(X;Y)=I(Y;X),
--   $$
--
--   equivalently $H(X)-H(X|Y)=H(Y)-H(Y|X)$. This lets one-sided bounds on mutual information proved by conditioning on the second variable be transferred to bounds that condition on the first.
--
--   **Formalization Note** Alphabets are finite types; a random variable is represented by its distribution (`FinDist`) and a pair or triple by its joint distribution, with triples on $\mathcal X\times(\mathcal Y\times\mathcal Z)$. Entropies, mutual informations and relative entropies are the published `WildeQIT` definitions, in bits ($\log=\log_2$, $0\log 0=0$). $I(Y;X)$ is `mutualInfo p.swap`.
-- source:
--   Wilde, From Classical to Quantum Shannon Theory, arXiv:1106.1445v8, https://arxiv.org/abs/1106.1445v8, Exercise 10.4.1, Eqs. (10.27)–(10.28), p. 295

import Definitions.hex_21.hex_5d.Def_WildeQIT_mutualInfo

namespace WildeQIT.PinskerRefined
open WildeQIT
theorem mutualInfo_swap {α β : Type} [Fintype α] [Fintype β] (p : FinDist (α × β)) :
    mutualInfo p.swap = mutualInfo p := by sorry
end WildeQIT.PinskerRefined
