-- Prove2me | Theorems.hex_18.hex_26.Thm_WeightedThreeSetPacking_Main_nonfinal_group_bound
-- name    : WeightedThreeSetPacking.Main.nonfinal_group_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:43:23.546039+00:00
-- url     : https://prove2.me/theorems/18260271-f825-4155-8bdb-21ac692eeda2
-- title:
--   Slack of a non-final group (Thiery Eq. (3.11))
-- statement:
--   Fix $a=5433/10000$, $c=773/1250$, cutoff $\ell=7$ and the thresholds $\kappa_0=a^{1/4}$, $\kappa_1=\sqrt a$, $\kappa_2=a$, $\kappa_3=a^2$; write $\varepsilon_i=1-\kappa_i$. Let $(G,w,A,O)$ be a weighted conflict graph satisfying the standing assumptions, with girth larger than $4$, and assume $A$ is square locally optimal for $s_0$-exchanges. Let $\mathcal G$ be a group of the non-final decomposition (`NonfinalGroup`). Then
--
--   $$\sum_{v\in\mathcal G}\Big(\frac{\Delta_v}{w_v}+\frac{\Psi_v}{w_v}\Big)\ \ge\ Q(\mathcal G)+c\,w(\mathcal G\cap S_1)+(c-3\varepsilon_0)\,w(\mathcal G\cap S_2)+(c-3\varepsilon_1)\,w(\mathcal G\cap S_3),$$
--
--   where $Q(X)=\sum_{v\in X}\sum_{o\in C_v}\sum_{i=1}^{3}\varepsilon_{i-1}\,w(N(o,S_{i+1}))$ is the layer credit.
--
--   This is Thiery's per-tree estimate, Eq. (3.11) in the proof of Theorem 3.7.1, combining the root-tree bounds (Lemmas 3.5.1, 3.5.2) and the pendant-tree bound (Lemma 3.6.1) with the numerical values of Table 2.
-- source:
--   Thiery, Approximation Algorithms for Independence Systems, PhD thesis (QMUL 2023), Lemmas 3.4.3–3.4.6, 3.5.1, 3.5.2, 3.6.1 and Eq. (3.11); Tong and Xu, arXiv:2610.10036v1, Table 2 and proof of Theorem 4.8

import Definitions.hex_8b.hex_28.Def_WeightedThreeSetPacking_Main_NonfinalGroup

namespace WeightedThreeSetPacking.Main
open scoped BigOperators

theorem nonfinal_group_bound {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (hvalid : ValidAnalysis D) (hparameters : FixedParameters D)
    (hgirth : (4 : ℕ∞) < D.graph.egirth) (hlocal : SquareLocal D s₀)
    (G : Finset V) (hG : NonfinalGroup D G) :
    slackSum D G ≥ layerCredit D G + c * mass D (G ∩ layerClass D 1) +
      (c - 3 * (1 - kappa 0)) * mass D (G ∩ layerClass D 2) +
      (c - 3 * (1 - kappa 1)) * mass D (G ∩ layerClass D 3) := by sorry

end WeightedThreeSetPacking.Main
