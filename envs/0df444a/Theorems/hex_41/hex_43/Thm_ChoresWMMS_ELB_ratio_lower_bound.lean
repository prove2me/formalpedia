-- Prove2me | Theorems.hex_41.hex_43.Thm_ChoresWMMS_ELB_ratio_lower_bound
-- name    : ChoresWMMS.ELB.ratio_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:54:15.74395+00:00
-- url     : https://prove2.me/theorems/4143c95f-7cb8-5184-8048-ea5321a9e7bd
-- title:
--   In $I_{t,K}$ every $\beta$-WMMS allocation has $\beta\ge qK/(K+t-1)$
-- statement:
--   This is the lower-bound half of Theorem 5.2 (eq. (30)) of Nguyen, Elbassioni and Rothe for their family $I_{t,K}$ (platform definition `ChoresWMMS_ELowerBound`).
--
--   Let $t\ge4$ and $K\ge1$ be integers, $g=1+\frac1t$ and $q=g^{t-3}$. If an allocation $A$ of $I_{t,K}$ is $\beta$-WMMS, that is, $v_x(A_x)\le\beta\,\mathrm{WMMS}_x$ for every agent $x$, then
--   $$
--   \beta\ \ge\ \frac{q\,K}{K+t-1}.
--   $$
--   In other words, no allocation of $I_{t,K}$ is better than $\frac{qK}{K+t-1}$-WMMS.
--
--   With $K=t^2$ the bound $\frac{q\,t^2}{t^2+t-1}=(1+\frac1t)^{t-3}\frac{t^2}{t^2+t-1}$ tends to $e$ as $t\to\infty$. So the universal WMMS approximation factor for chores is at least $e$, improving the bound $2$ of Theorem 4 of the mission paper.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Section 5.3, proof of Theorem 5.2, lower bound, eq. (30), p. 14.

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

namespace ChoresWMMS.ELB

open Finset

theorem ratio_lower_bound (t : ℕ) (ht : 4 ≤ t) (K : ℕ) [NeZero K] (β : ℝ) (A : Node K → Node K)
    (hA : IsApproxWMMS (inst t K) β A) :
    q t * K / (K + t - 1) ≤ β := by sorry

end ChoresWMMS.ELB
