-- Prove2me | Theorems.hex_32.hex_8b.Thm_FoundationsML_MultiClass_tree_level_disjoint_reach_count_bound
-- name    : FoundationsML.MultiClass.tree_level_disjoint_reach_count_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:56:20.262747+00:00
-- url     : https://prove2.me/theorems/328b556f-fb0e-53ec-9cd5-489afa04ab80
-- title:
--   Total reach count of nodes on $L$ levels with disjoint same-level reach sets is at most $mL$ (Kearns–Mansour 1998, proof of Theorem 5)
-- statement:
--   This is a counting step in the proof of Theorem 5 of Kearns and Mansour, *A Fast, Bottom-Up Decision Tree Pruning Algorithm with Near-Optimal Generalization* (ICML 1998).
--
--   Let $z_1,\dots,z_m\in\mathcal Z$ be a sample and let $V$ be a finite set of tree nodes. Each node $v$ has a depth $d_v\in\{0,1,\dots,L-1\}$ and a reach set $R_v\subseteq\mathcal Z$, the examples routed to $v$. Distinct nodes at the same depth have disjoint reach sets. Let $m_v=|\{i:z_i\in R_v\}|$.
--
--   **Lemma.**
--   $$
--   \sum_{v\in V}m_v\le m\,L .
--   $$
--
--   In the source, $V'$ consists of internal nodes of the optimal pruning $T_{\mathrm{opt}}$, so $L=\ell_{\mathrm{opt}}$. The bound $\sum_{v\in V'}m_v\le m\ell_{\mathrm{opt}}$ is combined with Cauchy–Schwarz to control the overpruning error in eq. (27) (`bottom_up_pruning_excess_error_sum_bound`).
--
--   **Formalization Note** The sample is an arbitrary deterministic tuple; counts are written as sums of indicators.
-- source:
--   Kearns and Mansour, A Fast, Bottom-Up Decision Tree Pruning Algorithm with Near-Optimal Generalization, ICML 1998, https://www.cis.upenn.edu/~mkearns/papers/pruning.pdf, Section 5, bound sum_{v in V'} m_v <= m l_opt before eq. (27), p. 13

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem tree_level_disjoint_reach_count_bound {𝒵 ι : Type*} (m : ℕ) (z : Fin m → 𝒵) (V : Finset ι) (depth : ι → ℕ)
    (reach : ι → Set 𝒵) (L : ℕ) (hdepth : ∀ v ∈ V, depth v < L)
    (hdisj : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → depth v = depth w → Disjoint (reach v) (reach w)) :
    ∑ v ∈ V, ∑ i, (reach v).indicator (fun _ => (1 : ℝ)) (z i) ≤ m * L := by sorry

end FoundationsML.MultiClass
