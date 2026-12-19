-- Prove2me | Theorems.hex_0e.hex_73.Thm_ChoresWMMS_approximate_share_normalization
-- name    : ChoresWMMS.approximate_share_normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:15:11.653552+00:00
-- url     : https://prove2.me/theorems/0e73f198-57af-5e04-846b-b1b56f0c5a75
-- title:
--   Approximate shares: $\mu_i\le\hat\mu_i\le(1+\delta)\mu_i$ and $\hat c_i(B_j)\le w_j$
-- statement:
--   An approximately optimal schedule gives an approximate share and a valid normalization.
--
--   Let $I=(N,M,w,v)$ be a valid instance (positive weights, nonnegative costs) and fix an agent $i$. Agent $i$'s weighted maximin share is
--   $$
--   \mu_i=\mathrm{WMMS}_i=w_i\min_{A}\max_{j\in N}\frac{v_i(A_j)}{w_j}.
--   $$
--   Read this as scheduling the chores (job sizes $v_i(h)$) on related machines with speeds $w_j$; the makespan of an allocation $B$ is $\hat\tau_i=\max_j v_i(B_j)/w_j$. Suppose $B$ is a $(1+\delta)$-approximate schedule, in the sense that $\hat\mu_i:=w_i\hat\tau_i\le(1+\delta)\mu_i$. Then
--
--   1. (eq. (18)) $\mu_i\le\hat\mu_i\le(1+\delta)\,\mu_i$;
--   2. (eq. (2) for the approximate normalization) if $\hat\mu_i>0$, the normalized costs $\hat c_i(h)=w_iv_i(h)/\hat\mu_i$ satisfy, for every bundle of the schedule,
--   $$
--   \hat c_i(B_j)=\sum_{h\in B_j}\frac{w_i\,v_i(h)}{\hat\mu_i}\le w_j\qquad(j\in N).
--   $$
--
--   In the source this justifies running the LP-and-rounding algorithm with the computable estimate $\hat\mu_i$ in place of the exact $\mathrm{WMMS}_i$. The schedule returned by the related-machine approximation scheme witnesses the packing property (2), so the multiscale fractional bound (Theorem 4.8) applies without knowing the exact share.
--
--   **Formalization Note** The makespan $\hat\tau_i$ is `unfairness I i B` and $\mathrm{WMMS}_i$ is `WMMS I i` from the mission's model definitions.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 4.4, p. 10, eq. (18) 'µ_i ≤ µ̂_i ≤ (1 + δ)µ_i' with µ̂_i = w_i τ̂_i, and 'Normalize instead by ĉ_i(h) = w_i v_i(h)/µ̂_i. The returned schedules themselves witness Equation (2)' (eq. (2): Lemma 3.3, p. 4).

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem approximate_share_normalization {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) (i : N) (δ : ℝ) (B : M → N)
    (hB : I.w i * unfairness I i B ≤ (1 + δ) * WMMS I i) :
    WMMS I i ≤ I.w i * unfairness I i B ∧
      I.w i * unfairness I i B ≤ (1 + δ) * WMMS I i ∧
      (0 < I.w i * unfairness I i B →
        ∀ j, ∑ e ∈ bundle B j, I.w i * I.v i e / (I.w i * unfairness I i B) ≤ I.w j) := by sorry

end ChoresWMMS
