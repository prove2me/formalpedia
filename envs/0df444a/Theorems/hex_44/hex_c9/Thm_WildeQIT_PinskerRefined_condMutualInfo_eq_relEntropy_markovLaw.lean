-- Prove2me | Theorems.hex_44.hex_c9.Thm_WildeQIT_PinskerRefined_condMutualInfo_eq_relEntropy_markovLaw
-- name    : WildeQIT.PinskerRefined.condMutualInfo_eq_relEntropy_markovLaw
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:55:41.162718+00:00
-- url     : https://prove2.me/theorems/44c9a7fd-b38c-5b7c-a3f8-e25f1db4cfe5
-- title:
--   $I(X;Y|Z)=D(p_{XYZ}\|p_{X|Z}p_{Y|Z}p_Z)$
-- statement:
--   Let $X,Y,Z$ be discrete random variables on finite alphabets with joint distribution $p_{XYZ}$, and let $p_{X|Z}\,p_{Y|Z}\,p_Z$ be its Markov law, the distribution with mass
--
--   $$
--   \frac{p_{XZ}(x,z)\,p_{YZ}(y,z)}{p_Z(z)}
--   $$
--
--   at $(x,y,z)$ (and $0$ where $p_Z(z)=0$), under which $X - Z - Y$ is a Markov chain. Then the conditional mutual information is the relative entropy of $p_{XYZ}$ with respect to its Markov law:
--
--   $$
--   I(X;Y|Z)=D\bigl(p_{XYZ}\,\big\|\,p_{X|Z}\,p_{Y|Z}\,p_Z\bigr).
--   $$
--
--   In particular the right-hand side is finite. Combined with Pinsker's inequality this gives the lower bound $I(X;Y|Z)\ge\frac{2}{\ln 2}\Delta^2$ of Theorem 10.8.3.
--
--   **Formalization Note** Alphabets are finite types; a random variable is represented by its distribution (`FinDist`) and a pair or triple by its joint distribution, with triples on $\mathcal X\times(\mathcal Y\times\mathcal Z)$. Entropies, mutual informations and relative entropies are the published `WildeQIT` definitions, in bits ($\log=\log_2$, $0\log 0=0$). $I(X;Y|Z)$ is `condMutualInfo` ($H(Y|Z)-H(Y|X,Z)$), the Markov law is `markovLaw p`, and the identity is stated in `EReal`.
-- source:
--   Wilde, From Classical to Quantum Shannon Theory, arXiv:1106.1445v8, https://arxiv.org/abs/1106.1445v8, proof of Theorem 10.8.3, p. 314 ("one can directly compute that I(X;Y|Z) = D(p_XYZ || p_X|Z p_Y|Z p_Z)")

import Definitions.hex_25.hex_87.Def_WildeQIT_condMutualInfo
import Definitions.hex_4c.hex_8c.Def_WildeQIT_relEntropy
import Definitions.hex_69.hex_1d.Def_WildeQIT_PinskerRefined_markovLaw

namespace WildeQIT.PinskerRefined
open WildeQIT
theorem condMutualInfo_eq_relEntropy_markovLaw {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : FinDist (α × β × γ)) :
    relEntropy p (markovLaw p).prob = ((condMutualInfo p : ℝ) : EReal) := by sorry
end WildeQIT.PinskerRefined
