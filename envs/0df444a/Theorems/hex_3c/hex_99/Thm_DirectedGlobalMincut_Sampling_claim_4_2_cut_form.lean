-- Prove2me | Theorems.hex_3c.hex_99.Thm_DirectedGlobalMincut_Sampling_claim_4_2_cut_form
-- name    : DirectedGlobalMincut.Sampling.claim_4_2_cut_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:43.50005+00:00
-- url     : https://prove2.me/theorems/3c99b9a5-e531-58e0-9bd0-23ee2386e5bd
-- title:
--   Claim 4.2 in cut form: fractional rooted connectivity suffices for a feasible $H_T$-flow
-- statement:
--   This is Claim 4.2 (Feasibility) with its hypothesis stated in cut form.
--
--   Let $G=(V,E)$ be a digraph with root $r$, let $T$ be a spanning $r$-arborescence, and let $H_T$ be the flow network of Section 4.1 with capacity $q(e)$ on the arc $s_{\mathrm{head}(e)}\to y_e$ and infinite capacity elsewhere. Let $x,q\in\mathbb R^E$ satisfy
--
--   1. $x\ge0$ and $x\le q$;
--   2. $x(E)=n-1$;
--   3. $x(\delta^-(S))\ge1$ for every rooted cut $S$, i.e. every nonempty $S\subseteq V\setminus\{r\}$.
--
--   Then there is a feasible flow $g$ on $H_T$ (nonnegative, within capacities, and satisfying the demands $d$) whose projection is $\pi(g)=x$.
--
--   The source assumes instead that $q$ dominates a point $x$ of the arborescence polytope $\mathcal A_r$. Points of $\mathcal A_r$ satisfy conditions 2 and 3, so this statement contains Claim 4.2. By Edmonds' theorem the two hypotheses are equivalent, but this version needs only the cut inequalities, so the existence of the flow called by Lemma 3.1 can be certified directly from the fractional rooted connectivity of $x$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.3, Claim 4.2 (Feasibility), p. 7: generalization in which the hypothesis 'q dominates a point x of the arborescence polytope A_r' is replaced by the cut form 'x >= 0, x(E) = n-1 and x(delta^-(S)) >= 1 for every rooted cut S' (no use of Edmonds' theorem); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

namespace DirectedGlobalMincut.Sampling

theorem claim_4_2_cut_form {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q x : Fin m → ℝ) (hx0 : ∀ e, 0 ≤ x e)
    (hxE : ∑ e, x e = (n : ℝ) - 1)
    (hxcut : ∀ S, IsRootedCut r S → 1 ≤ cutWeight G x S) (hdom : ∀ e, x e ≤ q e) :
    ∃ g, FeasibleFlow (warmNetwork G r T q) g ∧ warmProjection G r T g = x := by sorry

end DirectedGlobalMincut.Sampling
