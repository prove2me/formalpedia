-- Prove2me | Theorems.hex_2d.hex_b9.Thm_ChoresWMMS_ELB_wmms_sum_bound
-- name    : ChoresWMMS.ELB.wmms_sum_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:03:48.680801+00:00
-- url     : https://prove2.me/theorems/2db9cd17-d0c7-5320-b8a3-502872501163
-- title:
--   Lower-bound family: $\sum_x\mathrm{WMMS}_x\le(t+K-1)/q$
-- statement:
--   The total WMMS budget in the lower-bound family is at most $(t+K-1)/q$.
--
--   In the instance $I_{t,K}$ ($t\ge4$, $K\ge1$) with $q=g^{t-3}$ and $g=1+1/t$, the weighted maximin shares of all $2^K-1$ agents satisfy
--   $$
--   \sum_{x}\mathrm{WMMS}_x\;=\;\sum_{i=1}^{K}n_i\,\mu_i\;\le\;\frac{t+K-1}{q}.
--   $$
--
--   This is the budget estimate in the proof of the lower bound of Theorem 5.2: "$K\le\alpha\sum_{i=1}^Kn_i\mu_i\le\frac{\alpha}{q}(t+K-1)$". It follows from Lemma 5.5. The root contributes at most $t/q$, and each of the $K-1$ nonroot groups contributes $n_i\cdot\frac1{qn_i}=\frac1q$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 5.3, p. 14: 'By Theorem 5.5, K ≤ α Σ_{i=1}^K n_i µ_i ≤ (α/q)(t + K − 1)', using Lemma 5.5 eq. (29).

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

namespace ChoresWMMS.ELB

open Finset

theorem wmms_sum_bound (t : ℕ) (ht : 4 ≤ t) (K : ℕ) [NeZero K] :
    ∑ x : Node K, WMMS (inst t K) x ≤ ((t : ℝ) + K - 1) / q t := by sorry

end ChoresWMMS.ELB
