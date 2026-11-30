-- Prove2me | Theorems.hex_22.hex_a0.Thm_TriFreeEst247_Aux_lemma_3_8_avg
-- name    : TriFreeEst247.Aux.lemma_3_8_avg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:20:50.284144+00:00
-- url     : https://prove2.me/theorems/22a0cfc6-f763-532a-916d-e285e2870f42
-- title:
--   Lemma 3.8 (averaged form): one sampled block update
-- statement:
--   This is Lemma 3.8 with the expectation written as an explicit average over the fresh sample.
--
--   Let $n\ge3$, $\lambda\ge0$, $0<\eta<1/10$, $L=\lceil 2/\eta\rceil$ and $t_0=\lceil(1+\lambda)^2/\eta^2\rceil$. Fix a coloring $c$ of the vertices with $L$ colors, a block index $i$, and a set $H$ of currently retained edges contained in the non-monochromatic edges of $G$. For a sample $u=(u_1,\dots,u_{t_0})$ of vertices, let $H'(u)$ be obtained from $H$ by the block-$i$ update of Definition 3.6: every edge $xy$ of block $E_i$ is kept iff $\lambda\cdot\frac1{t_0}\#\{q: xu_q,yu_q\in H\}\le1$, and all other edges are unchanged. Then, with $u$ uniform in $V^{t_0}$,
--
--   $$
--   \mathbb E_u\Big[J_\lambda\big(E(G)\setminus H'(u)\big)\Big]-J_\lambda\big(E(G)\setminus H\big)\le \frac{\lambda\,|E_i|}{2n^2\sqrt{t_0}} .
--   $$
--
--   Here $J_\lambda(D)=|D|/n^2+\lambda\,\mathrm{Tri}(E(G)\setminus D)/n^3$.
--
--   **Formalization Note** The platform definition `expectedIncrease` parses as $\big(\sum_u J(\cdot)-J(\cdot)\big)/|V|^{t_0}$ (the big-operator body stops before the subtraction), which subtracts $J_\lambda(E\setminus H)$ only once; this statement places the subtraction inside the sum, i.e. it is the intended conditional expected increase.
-- source:
--   Shapira–Kushnir, Triangle-Freeness: Estimation Is as Easy as Testing (STOC 2027 #247), Lemma 3.8, p.13

import Mathlib
import Definitions.hex_e3.hex_d9.Def_TriFreeEst247_Main_BlockUpdates

namespace TriFreeEst247.Aux
open TriFreeEst247.Main

theorem lemma_3_8_avg {n : ℕ} (hn : 3 ≤ n) (G : Graph n) (lam η : ℝ)
    (hlam : 0 ≤ lam) (hη : 0 < η ∧ η < 1 / 10)
    (c : Fin n → Fin (colorCount η)) (i : Fin (colorCount η))
    (H : EdgeSet n) (hH : H ⊆ coloredEdges G c) :
    (∑ u : Fin (sampleCount lam η) → Fin n,
        (score G lam (edges G \ update G lam c i H u) - score G lam (edges G \ H))) /
      (Fintype.card (Fin (sampleCount lam η) → Fin n) : ℝ) ≤
      lam * ((edgeBlock G c i).card : ℝ) /
        (2 * (n : ℝ)^2 * Real.sqrt (sampleCount lam η : ℝ)) := by sorry

end TriFreeEst247.Aux
