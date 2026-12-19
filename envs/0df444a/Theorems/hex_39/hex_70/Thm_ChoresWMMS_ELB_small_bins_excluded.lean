-- Prove2me | Theorems.hex_39.hex_70.Thm_ChoresWMMS_ELB_small_bins_excluded
-- name    : ChoresWMMS.ELB.small_bins_excluded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:19:32.586088+00:00
-- url     : https://prove2.me/theorems/3970db50-4ab4-59f8-9cf2-67b1cbba2b0d
-- title:
--   Items of size $\ge\eta$ use only bins of capacity $\ge\eta$ (Lemma 5.6)
-- statement:
--   Items of size at least $\eta$ avoid bins of capacity below $\eta$ (packing step of Lemma 5.6).
--
--   Let a finite set of chores with nonnegative sizes $z_h$ be packed by $\sigma$ into bins with capacities $\mathrm{cap}_b$, so that every bin $b$ satisfies $\sum_{h:\sigma(h)=b}z_h\le\mathrm{cap}_b$. Let $S$ be a set of chores with $z_h\ge\eta$ for $h\in S$, and let $L$ be a set of bins with $\mathrm{cap}_b<\eta$ for $b\in L$. Then
--   $$
--   \sum_{h\in S} z_h\ \le \sum_{b\notin L}\mathrm{cap}_b .
--   $$
--
--   In Lemma 5.6 this is applied with $S$ the first $j$ blocks, $\eta=1/n_j$, and $L$ the bins of groups $j$ or later, whose capacities $\tau w_{j'}\le\tau w_j<1/n_j$ are too small. The remaining capacity $\tau R_{j-1}<t$ is then smaller than the total cost of the selected chores, which is more than $t$. This contradiction gives the WMMS lower bounds $\mu_1\ge t/\chi$ and $\mu_i\ge 1/(\chi n_i)$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Lemma 5.6, p. 14: 'Every one of these items costs at least 1/n_j. Every bin in group j or later has capacity at most τw_j = τχ/n_j < 1/n_j, since individual weights decrease. Thus all selected items must use earlier bins, of total capacity τR_{j−1} = τtχ < t. Their total cost is t + 1, a contradiction.'

import Mathlib

namespace ChoresWMMS.ELB

open Finset

theorem small_bins_excluded {H B : Type} [Fintype H] [Fintype B] [DecidableEq B]
    (σ : H → B) (z : H → ℝ) (cap : B → ℝ) (S : Finset H) (L : Finset B) (η : ℝ)
    (hz : ∀ h, 0 ≤ z h)
    (hpack : ∀ b, ∑ h ∈ univ.filter (fun h => σ h = b), z h ≤ cap b)
    (hη : ∀ h ∈ S, η ≤ z h) (hL : ∀ b ∈ L, cap b < η) :
    ∑ h ∈ S, z h ≤ ∑ b ∈ univ \ L, cap b := by sorry

end ChoresWMMS.ELB
