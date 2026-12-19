-- Prove2me | Theorems.hex_08.hex_5f.Thm_ChoresWMMS_threshold_nat
-- name    : ChoresWMMS.threshold_nat
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:42:13.476535+00:00
-- url     : https://prove2.me/theorems/085fff11-e37d-5fdc-837e-7f16296b4278
-- title:
--   In a canonical instance, $L_r=\sum_{j<r}W_j/w_r$ is a natural number
-- statement:
--   In a canonical instance, the thresholds $L_r$ of Section 4 are natural numbers, so they are legitimate item indices.
--
--   Let $I$ be a canonical instance whose agents are partitioned into groups $G_1,\dots,G_k$ of equal weight, with group weights $w_1>w_2>\dots>w_k$, sizes $n_1,\dots,n_k$ and totals $W_j=n_jw_j$. The paper defines (p. 9)
--   $$
--   L_1=0,\qquad L_r=\frac{\sum_{j<r}W_j}{w_r}\quad(r=2,\dots,k).
--   $$
--   Then for every $1\le r\le k$ there is a natural number $L$ with
--   $$
--   L_r=L .
--   $$
--   Concretely, $L_r=\sum_{j<r}n_j\cdot 2^{p_r-p_j}$, where $w_j=w_1/2^{p_j}$ with $p_j\in\mathbb N$.
--
--   The paper uses $L_r$ as an item index throughout Section 4. Examples are Claim 1 ("for any item $e_h$ with $h>L_r$"), the intervals $[L_i+1,L_i+n_i]$ in the proofs of Claims 6–8, and the bound $d_i\le L_i$. This theorem justifies those uses. In canonical instances it also discharges the integrality hypothesis $L_r\in\mathbb N$ of `ChoresWMMS.claim_6_proxy_total`, `claim_6_proxy_prefix`, `gamma_block_cost`, `gamma_total_cost` and `claim_6_zero_case`.
--
--   **Formalization Note** $L_r$ is `threshold I r`, the real number $(\sum_{j\in[1,r)}W_j)/w_r$. Group weights are the distinct agent weights in decreasing order (`groupWeight`). The statement asserts that this real number is the cast of some natural number.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4, p. 9: 'Denote L_1 = 0 and L_r = sum_{j<r} W_j / w_r for r = 2, ..., k.' together with Definition 2 (Canonical Instances), p. 7: 'w_i = w_1 / 2^p for some integer p >= 0'; L_r is used as an item index in Claim 1 (p. 9) and in the intervals [L_i + 1, L_i + n_i] of Claims 6-8 (pp. 12-14).

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem threshold_nat {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m))
    (hI : IsCanonical I) (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ numGroups I) :
    ∃ L : ℕ, threshold I r = L := by sorry

end ChoresWMMS
