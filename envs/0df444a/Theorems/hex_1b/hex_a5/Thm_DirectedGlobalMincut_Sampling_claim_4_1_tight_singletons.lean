-- Prove2me | Theorems.hex_1b.hex_a5.Thm_DirectedGlobalMincut_Sampling_claim_4_1_tight_singletons
-- name    : DirectedGlobalMincut.Sampling.claim_4_1_tight_singletons
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:27:34.384452+00:00
-- url     : https://prove2.me/theorems/1ba543bd-e3c0-53b2-af36-1dc035d17e35
-- title:
--   Claim 4.1 is tight: $(\mathbf 1_T+h)(\delta^-(\{v\}))=2$ for every $v\ne r$
-- statement:
--   Claim 4.1 is attained with equality at every singleton cut.
--
--   Let $G=(V,E)$ be a digraph with root $r$, let $T$ be a spanning $r$-arborescence, and let $g$ be a nonnegative flow on $H_T$ satisfying the demands. Let $h=\pi(g)$ be its projection to $E$. Then for every vertex $v\ne r$,
--   $$(\mathbf 1_T+h)\bigl(\delta^-(\{v\})\bigr)=2 .$$
--
--   Claim 4.1 gives $(\mathbf 1_T+h)(\delta^-(S))\ge2$ for every rooted cut $S$. This theorem shows that the constant $2$ cannot be improved for any flow: the cut condition is tight at all $n-1$ singleton cuts simultaneously. Equivalently, $1_T+h$ has rooted connectivity exactly $2$, not more.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Claim 4.1, p. 6 (the bound (1_T + h)(delta^-(S)) >= 2): sharpness -- equality holds at every singleton cut {v}, v != r; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
open Classical

namespace DirectedGlobalMincut.Sampling

theorem claim_4_1_tight_singletons {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) (g : (WarmNode r T × WarmNode r T) → ℝ)
    (hg : DemandFlow (warmNetwork G r T q) g) (v : Fin n) (hv : v ≠ r) :
    cutWeight G (fun e => incidence T e + warmProjection G r T g e) {v} = 2 := by sorry

end DirectedGlobalMincut.Sampling
