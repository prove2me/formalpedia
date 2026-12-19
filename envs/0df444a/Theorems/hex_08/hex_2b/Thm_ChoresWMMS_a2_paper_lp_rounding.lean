-- Prove2me | Theorems.hex_08.hex_2b.Thm_ChoresWMMS_a2_paper_lp_rounding
-- name    : ChoresWMMS.a2_paper_lp_rounding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:23:05.475152+00:00
-- url     : https://prove2.me/theorems/082b82b0-49ff-5b3b-b28b-a418ff15747b
-- title:
--   Theorem 2 rounding step: a feasible solution of the printed LP rounds to a $(2\alpha+\epsilon)$-WMMS allocation
-- statement:
--   This is the last step of the proof of Theorem 2 (Appendix A.2, pp. 29–30): "by rounding the solution of this program, we can find a $(2\alpha+\epsilon)$-WMMS allocation for any instance". It is stated for the program exactly as printed.
--
--   Let $(N,M,w,v)$ be an instance with positive weights and nonnegative costs, let $\alpha\ge1$ and $\epsilon>0$, and let $\mu_i$ be estimates with
--   $$
--   \mu_i\le\Bigl(1+\frac{\epsilon}{2\alpha}\Bigr)\mathrm{WMMS}_i .
--   $$
--   In the paper $\mu_i$ is the $(1+\frac\epsilon{2\alpha})$-approximation of $\mathrm{WMMS}_i$ returned by the makespan PTAS. Suppose $x$ is a feasible solution of the printed program, with the eligibility threshold written as $\mu_i$:
--   $$
--   \sum_{e_j\in M}v_i(e_j)\,x_{ij}\le\alpha\,\mu_i\ (\forall i),\qquad
--   \sum_{i:\,v_i(e_j)\le\mu_i}x_{ij}=1\ (\forall j),\qquad x_{ij}\ge0 .
--   $$
--   Then there is an integral allocation $A$ with
--   $$
--   v_i(A_i)\le(2\alpha+\epsilon)\,\mathrm{WMMS}_i\qquad\text{for every agent } i .
--   $$
--
--   The feasibility of the printed program is a separate question. As noted in the mission discussion, with eligibility threshold $\mathrm{WMMS}_i$ it can be infeasible even when an $\alpha$-WMMS allocation exists. This theorem covers only the rounding half of the argument, which is correct as stated.
--
--   **Formalization Note** The proof composes the platform theorems `ChoresWMMS.lp_solution_fractional` (cleaning $x$ to a fractional allocation on eligible pairs) and `ChoresWMMS.lp_round_two` (Shmoys–Tardos rounding with factor $2$).
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.2, proof of Theorem 2, pp. 29-30: second linear program (load <= α(1+ε/(2α))WMMS_i, eligibility v_i(e_j) <= (1+ε/(2α))WMMS_i) and 'Therefore, by rounding the solution of this program, we can find a (2α+ε)-WMMS allocation for any instance in polynomial time.'

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem a2_paper_lp_rounding {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : I.Valid)
    (α ε : ℝ) (hα : 1 ≤ α) (hε : 0 < ε) (μ : Fin n → ℝ)
    (hμ : ∀ i, μ i ≤ (1 + ε / (2 * α)) * WMMS I i)
    (x : Fin n → Fin m → ℝ) (hx0 : ∀ i j, 0 ≤ x i j)
    (hload : ∀ i, ∑ j, I.v i j * x i j ≤ α * μ i)
    (hcov : ∀ j, ∑ i ∈ univ.filter (fun i => I.v i j ≤ μ i), x i j = 1) :
    ∃ A : Fin m → Fin n, IsApproxWMMS I (2 * α + ε) A := by sorry

end ChoresWMMS
