-- Prove2me | Theorems.hex_2e.hex_55.Thm_TriFreeEst247_Aux_lemma_3_8_fixed
-- name    : TriFreeEst247.Aux.lemma_3_8_fixed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:30:33.083522+00:00
-- url     : https://prove2.me/theorems/2e555630-c705-57f5-85ed-01f46bb91879
-- title:
--   Lemma 3.8 (corrected): expected increase of one sampled block update
-- statement:
--   This is Lemma 3.8 (one sampled block update) with the expectation taken over the score *difference*.
--
--   Let $G$ be a graph on $n\ge3$ vertices, $\lambda\ge0$, $0<\eta<1/10$, $L=\lceil2/\eta\rceil$, $t_0=\lceil(1+\lambda)^2/\eta^2\rceil$, let $c:V\to\mathbb Z_L$ be a coloring and $i\in\mathbb Z_L$ a block, and let $H$ be a set of colored (non-monochromatic) edges of $G$, the currently retained edges. For a sample $u=(u_1,\dots,u_{t_0})\in V^{t_0}$ let $H'_u$ be obtained from $H$ by re-deciding every edge $xy$ of block $B_i$: it is kept exactly when $\lambda\,\hat d_u(x,y)\le1$, where $\hat d_u(x,y)=\frac1{t_0}\#\{q: xu_q,yu_q\in H\}$. If $u$ is uniform on $V^{t_0}$, then
--
--   $$
--   \mathbb E_u\Big[J_\lambda\big(E(G)\setminus H'_u\big)-J_\lambda\big(E(G)\setminus H\big)\Big]\le\frac{\lambda\,|B_i|}{2n^2\sqrt{t_0}},
--   $$
--
--   where $J_\lambda(D)=|D|/n^2+\lambda\operatorname{Tri}(E(G)\setminus D)/n^3$.
--
--   Summed over the $L$ stages, this bounds the total expected loss of the sampled procedure in Lemma 3.9.
--
--   **Formalization Note** The milestone `TriFreeEst247.Main.lemma_3_8` uses the definition `expectedIncrease`, whose big sum `∑ u, A u - B` parses as `(∑ u, A u) - B`; that statement is false (disproved). Here the sum of differences is written out explicitly, as the source intends.
-- source:
--   Shapira–Kushnir, Triangle-Freeness: Estimation Is as Easy as Testing (STOC 2027 #247), Lemma 3.8, p.13 (Definitions 3.6–3.7).

import Mathlib
import Definitions.hex_e3.hex_d9.Def_TriFreeEst247_Main_BlockUpdates

namespace TriFreeEst247.Aux
open TriFreeEst247.Main

theorem lemma_3_8_fixed {n : ℕ} (hn : 3 ≤ n) (G : Graph n) (lam η : ℝ)
    (hlam : 0 ≤ lam) (hη : 0 < η ∧ η < 1 / 10)
    (c : Fin n → Fin (colorCount η)) (i : Fin (colorCount η))
    (H : EdgeSet n) (hH : H ⊆ coloredEdges G c) :
    (∑ u : Fin (sampleCount lam η) → Fin n,
        (score G lam (edges G \ update G lam c i H u) - score G lam (edges G \ H))) /
      (Fintype.card (Fin (sampleCount lam η) → Fin n) : ℝ) ≤
      lam * ((edgeBlock G c i).card : ℝ) /
        (2 * (n : ℝ)^2 * Real.sqrt (sampleCount lam η : ℝ)) := by sorry

end TriFreeEst247.Aux
