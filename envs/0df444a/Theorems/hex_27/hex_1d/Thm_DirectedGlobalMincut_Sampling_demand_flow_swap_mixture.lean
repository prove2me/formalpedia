-- Prove2me | Theorems.hex_27.hex_1d.Thm_DirectedGlobalMincut_Sampling_demand_flow_swap_mixture
-- name    : DirectedGlobalMincut.Sampling.demand_flow_swap_mixture
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:07:39.928737+00:00
-- url     : https://prove2.me/theorems/271da2f4-adfd-517a-993b-5dc94202ba67
-- title:
--   Every demand flow in $H_T$ projects to a convex combination of swap-assignment sets $\mathbf 1_{R_i}$
-- statement:
--   Every demand flow in $H_T$ is a mixture of swap assignments.
--
--   Let $T$ be a spanning $r$-arborescence of $G$, and let $g$ be any nonnegative flow in the auxiliary network $H_T$ of Section 4.1 that routes the demand $d$. Capacities play no role. Then there is a probability distribution $w$ on a finite index set with the following properties.
--
--   1. **Validity.** Each index $i$ of positive weight carries an arc set $R_i\subseteq E(G)$ and a map $\sigma_i\colon T\to E(G)$ such that:
--      - no arc of $R_i$ enters $r$, and every non-root vertex is entered by exactly one arc of $R_i$;
--      - $\sigma_i$ is a bijection from $T$ onto $R_i$;
--      - every tree arc can be swapped for its image: $f\in P_T(\sigma_i(f))$.
--   2. **Exact marginals.** The projection $h=g|_E$ is the average of the indicators:
--   $$h=\sum_i w_i\,\mathbf 1_{R_i}.$$
--
--   Each $R_i$ comes with the integral flow of `assignment_flow`, and $T\uplus R_i$ splits into two $r$-arborescences by `swap_pair_decomposition`. Applied to a feasible flow with $h\le q$, sampling $i$ with probability $w_i$ therefore yields an integral $f=\mathbf 1_{R_i}$ with $\mathbb E[f]=h\le q$, $f(E)=n-1$, and $(\mathbf 1_T+f)(\delta^-(S))\ge2$. These are the conclusions of Lemma 3.1, obtained here without the flow-rounding step (Theorem 4.4).
--
--   **Formalization Note** The index type is an existentially quantified finite type, and the validity conditions are required only on the support of $w$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.1 (swap interpretation of H_T, p. 6), Claim 4.2 / Figure 3 (integral flows g_R), and Section 4.5 (flow rounding of the fractional h, Theorem 4.4); an alternative integral decomposition of demand flows via Birkhoff-von Neumann; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
open Classical
namespace DirectedGlobalMincut.Sampling

theorem demand_flow_swap_mixture {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) (g : (WarmNode r T × WarmNode r T) → ℝ)
    (hg : DemandFlow (warmNetwork G r T q) g) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (R : ι → Finset (Fin m)) (σ : ι → {f // f ∈ T} → Fin m),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, 0 < w i → R i ⊆ G.arcs ∧ (∀ a ∈ R i, G.head a ≠ r) ∧
        (∀ v, v ≠ r → ∃! a, a ∈ R i ∧ G.head a = v) ∧ Function.Injective (σ i) ∧
        (∀ e ∈ R i, ∃ f, σ i f = e) ∧ (∀ f, σ i f ∈ R i ∧ f.1 ∈ pathEdges G T (σ i f))) ∧
      ∀ e, warmProjection G r T g e = ∑ i, w i * incidence (R i) e := by sorry

end DirectedGlobalMincut.Sampling
