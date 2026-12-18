-- Prove2me | Theorems.hex_03.hex_22.Thm_ConstTimeSurgeryHGP_proposition_7
-- name    : ConstTimeSurgeryHGP.proposition_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:23.331015+00:00
-- url     : https://prove2.me/theorems/0322b5b5-c2e6-5465-87cb-68e2617bfacc
-- title:
--   Proposition 7: $d_1(\operatorname{cone}(\bar g))\ge d$ under relative expansion (corrected: notation of $\beta_d$ and $P_i$)
-- statement:
--   Let $C_\bullet=C_1\xrightarrow{\partial_C}C_0$ be a two-term complex, $c_1,\dots,c_t\in\ker\partial_C$ linearly independent, $d$ a natural number with $d\le d_1(C_\bullet)$, and $g[i]:G[i]_\bullet\to C_\bullet$ chain maps from three-term complexes satisfying gadget conditions 2 and 3 for $L=c_i$, with $g[i]_1$ $1$-sparse. Let $P_i$ be the set of basis vectors of $G[i]_1$ that $g[i]_1$ maps to nonzero vectors (they are mapped one-to-one onto the support of $c_i$). Suppose that $\beta_d(\partial_{G[i],1},P_i)\ge1$ for all $i$, that is,
--
--   $$
--   |\partial_{G[i],1}(v_i)|\ge\min\big(d,\ |S(v_i)\cap P_i|,\ |P_i\setminus S(v_i)|\big)\qquad\text{for all } v_i\in G[i]_1 .
--   $$
--
--   Then, with $\bar g=\sum_i g'[i]$,
--
--   $$
--   d_1(\operatorname{cone}(\bar g))\ge d .
--   $$
--
--   This replaces the boundary Cheeger condition of Proposition 4 by the weaker relative expansion used by universal adapters and extractor architectures.
--
--   **Formalization Note** $S(v)$ is the support of $v$; $P_i$ is `mappedCells (g i)`.
--
--   Differences from the source:
--   - correction: "$\beta_d(G[i]_i,P_i)\ge1$" → $\beta_d(\partial_{G[i],1},P_i)\ge1$; reason: typo; the displayed "In other words" inequality is about $\partial_{G[i],1}$ (evidence: the statement's display and (A28)).
--   - reading: "$P_i$ corresponds to the indices in $G[i]_1$ which are 1-to-1 connected to $c_i$ by $\partial_{G[i],1}$" → $P_i$ = basis vectors $u$ of $G[i]_1$ with $g[i]_1(u)\neq0$; reason: $\partial_{G[i],1}$ maps into $G[i]_0$, not to $C_1$; the proof uses $|S(v_i)\cap P_i|=|g[i]_1(v_i)|$ and $|P_i|=|c_i|$ (A29)-(A30), which hold for this $P_i$.
--   - correction: "$d_1(\operatorname{cone}(\bar g)\ge d$" → $d_1(\operatorname{cone}(\bar g))\ge d$; reason: missing parenthesis.
--   - reading: hypotheses of "the same proof as in Proposition 4" → gadget conditions 2, 3 and $1$-sparse $g[i]_1$ without condition 1; reason: the proof follows Proposition 4 with condition 1 replaced by relative expansion.
--   - generalization: $d$ is the distance of the hypergraph product code → any natural $d\le d_1(C_\bullet)$; reason: the proof uses only $|\tilde c|\ge d$ for nonzero $\tilde c\in\ker\partial_C$.
-- source:
--   Chang, He, Yoder, Zhu, Jochym-O'Connor, arXiv:2603.02157v1, Proposition 7, p. 24 (Definition 5, eq. (A25); proof eqs. (A26)-(A36), pp. 24-25)

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget

namespace ConstTimeSurgeryHGP

/-- Proposition 7 (arXiv:2603.02157v1, p. 24): Proposition 4's systolic bound under relative
expansion. If every `∂_{G[i],1}` satisfies `|∂_{G[i],1} v| ≥ min(d, |S(v) ∩ P_i|, |P_i ∖ S(v)|)`
for all `v ∈ G[i]_1`, where `P_i` is the set of basis cells of `G[i]_1` that `g[i]_1` maps onto
`supp c_i`, together with gadget conditions 2, 3 and 1-sparse `g[i]_1`, and `d ≤ d_1(C•)`, then
`d_1(cone(ḡ)) ≥ d`. -/
theorem proposition_7 {C : BasedComplex} (hC : IsTwoTerm C) {t : ℕ}
    (c : Fin t → C.Cell → ZMod 2) (hc : ∀ i, C.IsCycle 1 (c i))
    (hli : LinearIndependent (ZMod 2) c) {G : Fin t → BasedComplex}
    (g : ∀ i, ChainMap (G i) C) (hG : ∀ i, IsThreeTerm (G i)) (d : ℕ)
    (hrel : ∀ i, RelExpansionAtLeastOne (G i) (mappedCells (g i)) d)
    (h2 : ∀ i, GadgetCond2 (G i)) (h3 : ∀ i, GadgetCond3 (g i) (c i))
    (hsp : ∀ i, BlockSparse (g i).mat 1 1 1) (hd : (d : ℕ∞) ≤ C.sysDist 1) :
    (d : ℕ∞) ≤ (cone (sumMap g)).sysDist 1 := by sorry

end ConstTimeSurgeryHGP
