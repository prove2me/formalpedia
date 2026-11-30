-- Prove2me | Theorems.hex_2d.hex_ea.Thm_WildeQIT_PinskerRefined_mutualInfo_eq_relEntropy
-- name    : WildeQIT.PinskerRefined.mutualInfo_eq_relEntropy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:55:36.393556+00:00
-- url     : https://prove2.me/theorems/2dea4b75-d895-5565-84f8-49b216db5e16
-- title:
--   $I(X;Y)=D(p_{XY}\|p_X\otimes p_Y)$
-- statement:
--   Let $X$ and $Y$ be discrete random variables on finite alphabets $\mathcal X$ and $\mathcal Y$ with joint distribution $p_{XY}$ and marginals $p_X$, $p_Y$. Then the mutual information equals the relative entropy of the joint distribution with respect to the product of its marginals:
--
--   $$
--   I(X;Y)=D(p_{XY}\,\|\,p_X\otimes p_Y).
--   $$
--
--   In particular the right-hand side is finite: every pair $(x,y)$ with $p_{XY}(x,y)>0$ has $p_X(x)p_Y(y)>0$. This identity turns statements about relative entropy (non-negativity, Pinsker's inequality) into statements about mutual information.
--
--   **Formalization Note** Alphabets are finite types; a random variable is represented by its distribution (`FinDist`) and a pair or triple by its joint distribution, with triples on $\mathcal X\times(\mathcal Y\times\mathcal Z)$. Entropies, mutual informations and relative entropies are the published `WildeQIT` definitions, in bits ($\log=\log_2$, $0\log 0=0$). $I(X;Y)$ is `mutualInfo` ($H(X)-H(X|Y)$), $D$ is the extended-real `relEntropy`, and $p_X\otimes p_Y$ is `p.fst.prod p.snd`; the identity is stated in `EReal`.
-- source:
--   Wilde, From Classical to Quantum Shannon Theory, arXiv:1106.1445v8, https://arxiv.org/abs/1106.1445v8, Eq. (10.146), p. 313 (also used on p. 300, proof of Theorem 10.5.1)

import Definitions.hex_21.hex_5d.Def_WildeQIT_mutualInfo
import Definitions.hex_4c.hex_8c.Def_WildeQIT_relEntropy

namespace WildeQIT.PinskerRefined
open WildeQIT
theorem mutualInfo_eq_relEntropy {α β : Type} [Fintype α] [Fintype β] (p : FinDist (α × β)) :
    relEntropy p (p.fst.prod p.snd).prob = ((mutualInfo p : ℝ) : EReal) := by sorry
end WildeQIT.PinskerRefined
