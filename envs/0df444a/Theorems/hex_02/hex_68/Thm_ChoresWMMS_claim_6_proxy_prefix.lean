-- Prove2me | Theorems.hex_02.hex_68.Thm_ChoresWMMS_claim_6_proxy_prefix
-- name    : ChoresWMMS.claim_6_proxy_prefix
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:18:57.122794+00:00
-- url     : https://prove2.me/theorems/0268847d-8689-51a8-adea-290b2eadde8a
-- title:
--   Claim 6: if $v^\star_r(e_s)=w_p$ then $v^\star_r([1,s])\ge W_1+\dots+W_{p-1}$
-- statement:
--   This is the lower bound on proxy prefix sums in the chain of inequalities in the proof of Claim 6 (Section 4, pp. 12–13).
--
--   Use the notation of the proxy cost $v^\star_r$. Groups $1,\dots,k$ have weights $w_1>w_2>\dots>w_k$, sizes $n_q$ and totals $W_q=n_qw_q$. Assume $L_r=\big(\sum_{j<r}W_j\big)/w_r$ is a natural number, and that $v^\star_r(e_h)$ equals $w_q$ on the $q$-th block of items and $0$ beyond the last block.
--
--   Let $r<p\le k$. If the $s$-th item has proxy cost $v^\star_r(e_s)=w_p$, then
--
--   $$
--   \sum_{q=1}^{s}v^\star_r(e_q)\ \ge\ \sum_{q=1}^{L_r+n_r}w_r+\sum_{q=L_r+n_r+1}^{L_r+n_r+n_{r+1}}w_{r+1}+\dots+\sum_{q=L_r+\dots+n_{p-2}+1}^{L_r+\dots+n_{p-1}}w_{p-1}\ =\ \sum_{q=1}^{p-1}W_q .
--   $$
--
--   This is the step "$\sum_{q=1}^s v^\star_i(e_q)\ge\dots\ge\sum_{q=1}^{p-1}W_q$" of Claim 6. It shows that the first $s$ items would not fit into the bundles of the heavier groups of a WMMS partition.
--
--   **Formalization Note.** Weights must be positive and costs non-negative (`I.Valid`). The integrality of $L_r$ is the hypothesis `threshold I r = L`. $v^\star_r$ is `proxyCost` and $\sum_{q=1}^s v^\star_r(e_q)$ is `proxySum I r 1 s`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4, pp. 12-13, proof of Claim 6: chain 'sum_{q=1}^s v*_i(e_q) >= sum_{q=1}^{L_i+n_i} w_i + ... + sum w_{p-1} >= (sum_{q<i} W_q / w_i + n_i) w_i + n_{i+1} w_{i+1} + ... + n_{p-1} w_{p-1} >= sum_{q=1}^{p-1} W_q' where v*_i(e_s) = w_p

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem claim_6_proxy_prefix {n m : ℕ} (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r p s : ℕ)
    (hr1 : 1 ≤ r) (hrp : r < p) (hpk : p ≤ numGroups I) (L : ℕ) (hL : threshold I r = L)
    (hs : proxyCost I r s = groupWeight I p) :
    ∑ q ∈ Ico 1 p, groupTotal I q ≤ proxySum I r 1 s := by sorry

end ChoresWMMS
