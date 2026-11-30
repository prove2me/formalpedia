-- Prove2me | Theorems.hex_0c.hex_12.Thm_WeightedThreeSetPacking_Main_thiery_nonfinal_bound
-- name    : WeightedThreeSetPacking.Main.thiery_nonfinal_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:16:35.486021+00:00
-- url     : https://prove2.me/theorems/0c120097-c532-40c0-94ff-42af82cbf998
-- title:
--   Thiery's nonfinal root and pendant bounds, summed per layer class
-- statement:
--   Fix $a=5433/10000$, $c=773/1250$, cutoff $\ell=7$ and the thresholds $\kappa_0=a^{1/4}$, $\kappa_1=\sqrt a$, $\kappa_2=a$, $\kappa_3=a^2$; write $\varepsilon_i=1-\kappa_i$. Let $(G,w,A,O)$ be a weighted conflict graph satisfying the standing assumptions. Suppose its girth exceeds $4s_0+2$ and $A$ is square locally optimal for $s_0$-exchanges.
--
--   Let $S_1,S_2,S_3$ be the first three layer classes of Thiery's recursive decomposition of $A$: $S_1=D_1$, $S_2=D_2\,\dot\cup\,P_2$, $S_3=D_3\,\dot\cup\,P_3$. Then
--   $$\sum_{v\in S_1\cup S_2\cup S_3}\Big(\frac{\Delta_v}{w_v}+\frac{\Psi_v}{w_v}\Big)\ \ge\ Q(S_1\cup S_2\cup S_3)+c\,w(S_1)+(c-3\varepsilon_0)\,w(S_2)+(c-3\varepsilon_1)\,w(S_3).$$
--   Here $Q(X)=\sum_{v\in X}\sum_{o\in C_v}\sum_{i=1}^{3}\varepsilon_{i-1}\,w(N(o,S_{i+1}))$ is the layer credit.
--
--   This aggregates, over all decomposition trees with nonfinal roots, Thiery's root bounds $\chi^{(7)}_{-1},\chi^{(7)}_0,\chi^{(7)}_1$ and pendant bounds $\nu_0,\nu_1$. With the parameters above, all of these coefficients exceed $c$ (Table 2), so every vertex in the first three classes receives the stated coefficient. Together with the final-component bounds of Lemmas 4.4 and 4.5, it yields Theorem 4.8.
-- source:
--   Tong and Xu, Breaking the √3 Barrier for Maximum Weighted 3-Set Packing, arXiv:2610.10036v1, Table 2 (p. 14) and proof of Theorem 4.8 (pp. 21–22); Thiery, Approximation Algorithms for Independence Systems, PhD thesis (QMUL 2023), Corollary 3.2.8, Lemmas 3.5.1, 3.5.2, 3.6.1 and Eq. (3.11) in the proof of Theorem 3.7.1

import Definitions.hex_37.hex_82.Def_WeightedThreeSetPacking_Main_Analysis

namespace WeightedThreeSetPacking.Main
open scoped BigOperators

/-- Thiery's root and pendant bounds for the nonfinal layer classes
(Thiery [Thi23, Cor. 3.2.8, Lemmas 3.5.1, 3.5.2, 3.6.1, Eq. (3.11)]), specialized as in
Tong and Xu, arXiv:2610.10036v1, Table 2 (p. 14) and proof of Theorem 4.8 (pp. 21–22). -/
theorem thiery_nonfinal_bound {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (hvalid : ValidAnalysis D) (hparameters : FixedParameters D)
    (hgirth : ((4 * s₀ + 2 : ℕ) : ℕ∞) < D.graph.egirth)
    (hlocal : SquareLocal D s₀) :
    slackSum D (layerClass D 1 ∪ layerClass D 2 ∪ layerClass D 3) ≥
      layerCredit D (layerClass D 1 ∪ layerClass D 2 ∪ layerClass D 3) +
      c * mass D (layerClass D 1) +
      (c - 3 * (1 - kappa 0)) * mass D (layerClass D 2) +
      (c - 3 * (1 - kappa 1)) * mass D (layerClass D 3) := by sorry

end WeightedThreeSetPacking.Main
