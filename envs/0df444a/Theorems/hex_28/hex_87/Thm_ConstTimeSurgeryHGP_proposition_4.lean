-- Prove2me | Theorems.hex_28.hex_87.Thm_ConstTimeSurgeryHGP_proposition_4
-- name    : ConstTimeSurgeryHGP.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:15.884727+00:00
-- url     : https://prove2.me/theorems/2887e4b1-22c1-5a39-9e3e-58b1d2632009
-- title:
--   Proposition 4: $d^1(\operatorname{cone}(\bar g))\ge 1$ and $d_1(\operatorname{cone}(\bar g))\ge d$
-- statement:
--   Let $C_\bullet=C_1\xrightarrow{\partial_C}C_0$ be a two-term complex, $c_1,\dots,c_t\in\ker\partial_C$ linearly independent, and $g[i]:G[i]_\bullet\to C_\bullet$ chain maps from three-term complexes such that, for every $i$,
--
--   1. $\partial_{G[i],1}$ has boundary Cheeger constant at least $1$ (gadget condition 1);
--   2. $H_0(G[i]_\bullet)=0$ and $H_{-1}(G[i]_\bullet)=0$ (condition 2);
--   3. $\ker\partial_{G[i],1}=\{0,\mathbf 1\}$, $\mathbf 1\neq0$, and $g[i]_1(\mathbf 1)=c_i$ (condition 3);
--   4. $g[i]_1$ is $1$-sparse.
--
--   Let $\bar g=\sum_i g'[i]$. Then
--
--   $$
--   d^1(\operatorname{cone}(\bar g))\ge1,\qquad d_1(\operatorname{cone}(\bar g))\ge d\ \text{ for every natural } d\le d_1(C_\bullet).
--   $$
--
--   The second bound says that attaching the gadgets does not lower the distance of the codewords that are not measured; together with Proposition 3 it gives the distance of the compacted code (Proposition 5).
--
--   **Formalization Note** $d_1(C_\bullet)$ is the classical distance $d_C$. Distances are in $\mathbb N\cup\{\infty\}$, so the first clause also holds when $H^1(\operatorname{cone}(\bar g))$ is trivial.
--
--   Differences from the source:
--   - generalization: $d$ is the distance of the hypergraph product code → any natural $d\le d_1(C_\bullet)$; reason: the proof uses only $|\tilde c|\ge d$ for nonzero $\tilde c\in\ker\partial_C$, i.e. $d\le d_1(C_\bullet)$, which the paper's $d$ satisfies by (32).
--   - generalization: gadgets from Lemma 1 (conditions 1-5) → conditions 1, 2, 3 and $1$-sparse $g[i]_1$; reason: the proof uses only these; gadgets satisfying 1-5 satisfy them.
-- source:
--   Chang, He, Yoder, Zhu, Jochym-O'Connor, arXiv:2603.02157v1, Proposition 4, p. 13; proof Appendix A, eqs. (A14)-(A24), pp. 22-23

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget

namespace ConstTimeSurgeryHGP

/-- Proposition 4 (arXiv:2603.02157v1, p. 13, proof pp. 22-23): with the data of Section III A
(gadget conditions 1, 2, 3 and 1-sparse `g[i]_1`), `d^1(cone(ḡ)) ≥ 1`, and
`d_1(cone(ḡ)) ≥ d` for every natural `d ≤ d_1(C•)`. -/
theorem proposition_4 {C : BasedComplex} (hC : IsTwoTerm C) {t : ℕ}
    (c : Fin t → C.Cell → ZMod 2) (hc : ∀ i, C.IsCycle 1 (c i))
    (hli : LinearIndependent (ZMod 2) c) {G : Fin t → BasedComplex}
    (g : ∀ i, ChainMap (G i) C) (hG : ∀ i, IsThreeTerm (G i))
    (h1 : ∀ i, CheegerAtLeastOne (G i)) (h2 : ∀ i, GadgetCond2 (G i))
    (h3 : ∀ i, GadgetCond3 (g i) (c i)) (hsp : ∀ i, BlockSparse (g i).mat 1 1 1) :
    1 ≤ (cone (sumMap g)).cosysDist 1 ∧
      ∀ d : ℕ, (d : ℕ∞) ≤ C.sysDist 1 → (d : ℕ∞) ≤ (cone (sumMap g)).sysDist 1 := by sorry

end ConstTimeSurgeryHGP
