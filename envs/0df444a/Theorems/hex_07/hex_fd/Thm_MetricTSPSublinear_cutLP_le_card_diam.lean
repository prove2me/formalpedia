-- Prove2me | Theorems.hex_07.hex_fd.Thm_MetricTSPSublinear_cutLP_le_card_diam
-- name    : MetricTSPSublinear.cutLP_le_card_diam
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:36:52.425909+00:00
-- url     : https://prove2.me/theorems/07fda510-d386-561e-97c4-ad51ac750414
-- title:
--   $K(S)\le|S|\cdot\mathrm{diam}(S)/2$
-- statement:
--   An upper estimate for the induced Cut LP values $K(S)$ of Azarmehr–Behnezhad (Section 4.2: "$K(S)$ is the optimal value of the Cut LP on the metric induced by a vertex set $S$"). It comes from the half-cycle construction used in the proofs of **Claim 3.3** and **Lemma 4.4**: "Setting $x_e=1/2$ on the edges of this cycle is a feasible solution of the Cut LP (P)."
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$, $S\subseteq V$, and $D$ bounds all distances within $S$: $d(u,v)\le D$ for $u,v\in S$.
--
--   **Claim.**
--   $$K(S)\le\frac{|S|\,D}2 .$$
--
--   Together with `net_size_via_cutLP` ($|S|\,r\le2K(S)$ for $r$-separated $S$), this sandwiches $K(S)$ between $|S|$ times half the minimum separation and $|S|$ times half the diameter.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, half-cycle construction in proofs of Claim 3.3 (p.11) and Lemma 4.4 (p.14); K(S) of Section 4.2

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_le_card_diam {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (D : ℝ) (hD : ∀ u ∈ S, ∀ v ∈ S, d u v ≤ D) :
    cutLP d S ≤ (S.card : ℝ) * D / 2 := by sorry

end MetricTSPSublinear
