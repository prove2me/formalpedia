-- Prove2me | Theorems.hex_27.hex_99.Thm_ChoresWMMS_small_jobs_greedy_packing
-- name    : ChoresWMMS.small_jobs_greedy_packing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:52:40.589956+00:00
-- url     : https://prove2.me/theorems/279937f5-2a90-5524-8c5a-f05f0a6ad253
-- title:
--   Greedy packing of small jobs: loads stay $\le(1+\epsilon)C_k$ when total work fits
-- statement:
--   Small jobs can be added greedily with overflow at most an $\epsilon$-fraction of each capacity (the small-jobs step of the Hochbaum–Shmoys PTAS).
--
--   Let $N$ be a finite nonempty set of machines with capacities $C_k$ and current loads $\ell_k\le(1+\epsilon)C_k$. Let $S$ be a finite set of jobs with sizes $p_e\ge0$, all small: $p_e\le\epsilon\,C_k$ for every job $e\in S$ and every machine $k$. If the total work fits,
--   $$
--   \sum_{k}\ell_k+\sum_{e\in S}p_e\ \le\ \sum_k C_k ,
--   $$
--   then there is an assignment $A:S\to N$ such that every machine $k$ ends with load
--   $$
--   \ell_k+\sum_{e\in S,\ A(e)=k}p_e\ \le\ (1+\epsilon)\,C_k .
--   $$
--
--   In the scheduling view of Appendix A.2, machines are agents with speeds $w_k$, the capacity for a guessed makespan $T$ is $C_k=T\,w_k$, and jobs are the items with sizes $v_i(e)$. After the large jobs are placed, the small ones are added one by one to any machine whose load has not yet reached its capacity, which exists while the total work fits. This is why the relaxed decision procedure only overshoots the guess by a factor $1+\epsilon$.
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (p. 29): PTAS of [21] for WMMS_i; [21] Hochbaum & Shmoys, SIAM J. Comput. 17(3):539-551, 1988, small-job phase of the dual approximation algorithm.

import Mathlib

namespace ChoresWMMS

open Finset

theorem small_jobs_greedy_packing {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [DecidableEq M]
    (C ℓ : N → ℝ) (p : M → ℝ) (ε : ℝ) (S : Finset M)
    (hp0 : ∀ e ∈ S, 0 ≤ p e) (hsmall : ∀ e ∈ S, ∀ k, p e ≤ ε * C k)
    (hℓ : ∀ k, ℓ k ≤ (1 + ε) * C k)
    (htot : ∑ k, ℓ k + ∑ e ∈ S, p e ≤ ∑ k, C k) :
    ∃ A : M → N, ∀ k, ℓ k + ∑ e ∈ S.filter (fun e => A e = k), p e ≤ (1 + ε) * C k := by sorry

end ChoresWMMS
