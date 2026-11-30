-- Prove2me | Theorems.hex_37.hex_2f.Thm_MetricTSPSublinear_cutLP_far_point
-- name    : MetricTSPSublinear.cutLP_far_point
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:01:10.543484+00:00
-- url     : https://prove2.me/theorems/372fc247-abd8-58f1-851f-454a935fc309
-- title:
--   Adding a far terminal: $d(v,S)-\mathrm{diam}(S)\le K(S\cup v)-K(S)\le d(v,S)$
-- statement:
--   Two-sided control of the increment of the induced Cut LP value when a single far terminal is added. This is the situation of terminal refinement in Azarmehr–Behnezhad (Section 2.2.1, comparing $K(S\cup N)$ with $K(S)$). $K(S)$ is "the optimal value of the Cut LP on the metric induced by a vertex set $S$" (Section 4.2).
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$, $S\subseteq V$ is nonempty, and $v\notin S$. Let $\delta$ bound the diameter of $S$, and let $\rho$ be a lower bound on the distance from $v$ to $S$:
--   $$d(a,b)\le\delta\ (a,b\in S),\qquad d(s,v)\ge\rho\ (s\in S),\qquad\delta\le\rho .$$
--
--   **Claim.**
--
--   1. $K(S)+(\rho-\delta)\le K(S\cup\{v\})$;
--   2. $K(S\cup\{v\})\le K(S)+d(s,v)$ for every $s\in S$.
--
--   So when $v$ is far from $S$ compared with the diameter of $S$, adding $v$ increases the Cut LP value by $d(v,S)$ up to an error of at most $\operatorname{diam}(S)$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.2.1 terminal refinement (K(S∪N) vs K(S)); Section 4.2 K(S) (p.14)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_far_point {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (v : Fin n) (hv : v ∉ S) (hS : S.Nonempty) (δ ρ : ℝ)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, d a b ≤ δ) (hfar : ∀ s ∈ S, ρ ≤ d s v) (hρ : δ ≤ ρ) :
    cutLP d S + (ρ - δ) ≤ cutLP d (insert v S) ∧
      ∀ s ∈ S, cutLP d (insert v S) ≤ cutLP d S + d s v := by sorry

end MetricTSPSublinear
