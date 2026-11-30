-- Prove2me | Theorems.hex_33.hex_24.Thm_DirectedGlobalMincut_Sampling_tree_recovery_flow
-- name    : DirectedGlobalMincut.Sampling.tree_recovery_flow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:12:52.632761+00:00
-- url     : https://prove2.me/theorems/332400f9-d8b7-5a8d-9b48-591506c30532
-- title:
--   Without capacities, $H_T$ routes its demands with projection $\mathbf 1_T$
-- statement:
--   Without capacities, the auxiliary network recovers the tree.
--
--   Let $T$ be a spanning $r$-arborescence of $G$ and let $H_T$ be the auxiliary network of Section 4.1: it has a source $s_v$ (demand $-1$) for each $v\ne r$, a node $y_e$ for each arc $e$, a sink $t_f$ (demand $+1$) for each tree arc $f$, arcs $s_{\mathrm{head}(e)}\to y_e$, and arcs $y_e\to t_f$ for $f\in P_T(e)$. Then, ignoring capacities, $H_T$ has a nonnegative flow satisfying all demands whose projection onto the arcs of $G$ is the indicator of $T$:
--
--   $$h=g|_E=\mathbf 1_T .$$
--
--   Namely, route one unit $s_v\to y_f\to t_f$ along the tree arc $f$ entering $v$. This is the paper's remark that the flow $g_0$ "corresponds to $h=\mathbf 1_T$ and recovers $T$". Capacities $q$ then force the unit of in-degree of each vertex to spread over other arcs, which is the source of the marginal improvement.
--
--   **Formalization Note** `DemandFlow` checks nonnegativity, support on the arcs and the demands, but not capacities; the capacity vector $q$ is therefore irrelevant here.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.1, p. 6: 'without the capacity constraints on edges a_e, for each (u,v) = f in E(T), we could just route 1 unit of flow from s_v to y_f to t_f. The flow g_0 corresponds to h = 1_T and recovers T'; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
namespace DirectedGlobalMincut.Sampling

theorem tree_recovery_flow {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) :
    ∃ g, DemandFlow (warmNetwork G r T q) g ∧ warmProjection G r T g = incidence T := by sorry

end DirectedGlobalMincut.Sampling
