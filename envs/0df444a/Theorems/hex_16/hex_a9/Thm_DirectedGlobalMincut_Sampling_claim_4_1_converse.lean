-- Prove2me | Theorems.hex_16.hex_a9.Thm_DirectedGlobalMincut_Sampling_claim_4_1_converse
-- name    : DirectedGlobalMincut.Sampling.claim_4_1_converse
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:21:50.024456+00:00
-- url     : https://prove2.me/theorems/16a91404-0f14-5282-8be5-1b4dbb9de013
-- title:
--   Converse of Claim 4.1: the cut condition characterizes projections of $H_T$-flows
-- statement:
--   This is the converse of Claim 4.1 (arbitrary nonnegative real weights).
--
--   Let $G=(V,E)$ be a digraph with root $r$, let $T$ be a spanning $r$-arborescence, and let $H_T$ be the auxiliary flow network of Section 4.2:
--
--   - every non-root vertex $v$ is a source of demand $1$;
--   - each arc $e$ is a node that receives flow from $\mathrm{head}(e)$ when $\mathrm{head}(e)\ne r$;
--   - each tree arc $f\in T$ is a sink of demand $1$ that receives flow from every arc node $e$ with $f\in P_T(e)$.
--
--   Here $P_T(e)$ is the fundamental path of $e$ in $T$. For a flow $g$ on $H_T$, its projection $\pi(g)\in\mathbb R^E$ is the flow from $\mathrm{head}(e)$ to $e$, and $\pi(g)(e)=0$ for arcs into $r$. The capacity vector $q$ plays no role.
--
--   Let $h\in\mathbb R_{\ge0}^E$. Suppose
--   $$
--   h(E)=n-1\qquad\text{and}\qquad (\mathbf 1_T+h)(\delta^-(S))\ge2\quad\text{for every rooted cut }S\ (\emptyset\ne S\subseteq V\setminus\{r\}).
--   $$
--   Then there is a demand-satisfying flow $g$ on $H_T$ with $\pi(g)=h$.
--
--   Since the projection of a demand-satisfying flow is nonnegative with total mass $n-1$, this and Claim 4.1 together show that the projections of demand-satisfying flows on $H_T$ are exactly the nonnegative vectors $h$ with $h(E)=n-1$ and $(\mathbf 1_T+h)(\delta^-(S))\ge2$ for every rooted cut $S$. The rounding step of Algorithm 1 can therefore work with any fractional point satisfying the cut condition, without first producing a flow.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.2, Claim 4.1 and the auxiliary network H_T (p. 6), together with the Hall-condition argument of Section 4.3 (p. 7): converse of Claim 4.1 (arbitrary nonnegative real weights) -- if h(E) = n-1 and (1_T + h)(delta^-(S)) >= 2 for all rooted cuts S, then h is the projection of a demand-satisfying flow on H_T; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

namespace DirectedGlobalMincut.Sampling

theorem claim_4_1_converse {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) (h : Fin m → ℝ) (h0 : ∀ e, 0 ≤ h e)
    (htot : ∑ e, h e = (n : ℝ) - 1)
    (hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) :
    ∃ g : (WarmNode r T × WarmNode r T) → ℝ, DemandFlow (warmNetwork G r T q) g ∧
      warmProjection G r T g = h := by sorry

end DirectedGlobalMincut.Sampling
