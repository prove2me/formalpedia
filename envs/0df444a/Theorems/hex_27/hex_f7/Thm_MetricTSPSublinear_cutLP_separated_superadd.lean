-- Prove2me | Theorems.hex_27.hex_f7.Thm_MetricTSPSublinear_cutLP_separated_superadd
-- name    : MetricTSPSublinear.cutLP_separated_superadd
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:10:31.106341+00:00
-- url     : https://prove2.me/theorems/27f7a8bd-7ff4-51a5-a468-2992853e9bcd
-- title:
--   Separated parts add up: $d(S,T)\ge\delta_S+\delta_T+\lambda\Rightarrow K(S)+K(T)+\lambda\le K(S\cup T)$
-- statement:
--   Superadditivity of the induced Cut LP value $K(S)$ of Azarmehr–Behnezhad for well-separated terminal sets. It is the LP counterpart of the paper's decomposition of the instance into far-apart parts whose local LP values add up (Section 6, local solutions and Claim 6.1). $K(S)$ is "the optimal value of the Cut LP on the metric induced by a vertex set $S$" (Section 4.2).
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$. $S,T\subseteq V$ are nonempty and disjoint, with diameters at most $\delta_S$ and $\delta_T$:
--   $$d(a,b)\le\delta_S\ (a,b\in S),\qquad d(a,b)\le\delta_T\ (a,b\in T).$$
--   Let $\lambda\ge0$ and assume every cross distance exceeds the two diameters by at least $\lambda$:
--   $$d(s,t)\;\ge\;\delta_S+\delta_T+\lambda\qquad(s\in S,\ t\in T).$$
--
--   **Claim.**
--   $$K(S)+K(T)+\lambda\;\le\;K(S\cup T).$$
--
--   Together with the gluing bound $K(S\cup T)\le K(S)+K(T)+d(s,t)$ (platform theorem `MetricTSPSublinear.cutLP_union_le`), this pins down $K(S\cup T)$ up to the diameters when the two parts are far apart.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 6 (local solutions on separated cells, Claim 6.1), Section 2.1.1 Cut LP (P), Section 4.2 K(S) (p.14)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_separated_superadd {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S T : Finset (Fin n)) (hST : Disjoint S T) (hSne : S.Nonempty) (hTne : T.Nonempty)
    (δS δT lam : ℝ) (hlam : 0 ≤ lam)
    (hdS : ∀ a ∈ S, ∀ b ∈ S, d a b ≤ δS) (hdT : ∀ a ∈ T, ∀ b ∈ T, d a b ≤ δT)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, δS + δT + lam ≤ d s t) :
    cutLP d S + cutLP d T + lam ≤ cutLP d (S ∪ T) := by sorry

end MetricTSPSublinear
