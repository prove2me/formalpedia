-- Prove2me | Theorems.hex_0e.hex_0e.Thm_MetricTSPSublinear_peeling_degree
-- name    : MetricTSPSublinear.peeling_degree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:53:06.956957+00:00
-- url     : https://prove2.me/theorems/0e0efa13-79b0-5bc7-8667-02f69827967b
-- title:
--   Peeling lowers every degree below $\Delta$ with high probability
-- statement:
--   The degree guarantee of the **peeling phase** in Section 9.2.2 of Azarmehr–Behnezhad: "as a result of removing $X$ from the conflict graph, the maximum degree falls below $\Delta$ with high probability."
--
--   **The peeling process.** Let $G$ be a finite simple graph on a vertex set $W$, and let $T$ be a number of attempts. The process maintains a removed set $X$, initially empty, and receives a sequence $f=(f_1,\dots,f_T)\in W^T$ of sampled vertices. In attempt $k$, if $u=f_k\notin X$, then $u$ becomes a pivot and $u$ together with all its neighbours is added to $X$; otherwise nothing happens. Let $X_f$ be the removed set after the $T$ attempts.
--
--   **Claim.** For every vertex $v$ and every threshold $\Delta\in\mathbb N$, the number of sample sequences $f\in W^T$ after which $v$ survives ($v\notin X_f$) and still has more than $\Delta$ neighbours outside $X_f$ is at most
--   $$
--   \big(|W|-(\Delta+1)\big)^T.
--   $$
--   Equivalently, for uniformly random $f$,
--   $$
--   \Pr\big[v\notin X_f\ \text{ and }\ \deg_{G\setminus X_f}(v)>\Delta\big]\;\le\;\Big(1-\frac{\Delta+1}{|W|}\Big)^T\le e^{-T(\Delta+1)/|W|}.
--   $$
--   With $T=\tilde O(|W|/\Delta)$ attempts this is polynomially small, and a union bound over the vertices gives the paper's statement that after peeling the maximum degree is at most $\Delta$ with high probability.
--
--   **Formalization Note** The process is `MTSPPEEL.run` from the published definition module `MTSPR_MATH3` (`nbr G v` is the neighbourhood of $v$). Probability is expressed by counting tuples in $W^T$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.2.2, Peeling Phase (p.39): 'As a result of removing X from the conflict graph, the maximum degree falls below Delta with high probability'

import Mathlib
import Definitions.hex_99.hex_35.Def_MTSPR_MATH3

open scoped Classical

namespace MetricTSPSublinear

theorem peeling_degree {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (Δ T : ℕ) (v : W) :
    (Finset.univ.filter (fun f : Fin T → W => v ∉ (MTSPPEEL.run G T f).X ∧
        Δ < (MTSPPEEL.nbr G v \ (MTSPPEEL.run G T f).X).card)).card ≤
      (Fintype.card W - (Δ + 1)) ^ T := by sorry

end MetricTSPSublinear
