-- Prove2me | Theorems.hex_14.hex_df.Thm_ChoresWMMS_large_jobs_rounding_loss
-- name    : ChoresWMMS.large_jobs_rounding_loss
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:58:43.313184+00:00
-- url     : https://prove2.me/theorems/14df2bc0-6c13-56a0-b13c-fcfc7c6232a0
-- title:
--   Rounding $\le1/\epsilon$ jobs to mesh $\epsilon^2C$ loses $\le\epsilon C$; $\le\lfloor1/\epsilon^2\rfloor+1$ classes
-- statement:
--   Rounding large job sizes to a grid of mesh $\epsilon^2C$ loses at most $\epsilon C$ per machine (Hochbaum–Shmoys).
--
--   Let $C>0$, $\epsilon>0$, and let $S$ be a finite set of jobs on one machine with sizes $p_e\le C$ and $|S|\,\epsilon\le1$ (at most $1/\epsilon$ jobs; cf. [large_jobs_per_machine](p2m:theorem/d7c81a16-be00-5fc0-b72d-cc582311c23f)). Round every size down to the grid of mesh $u=\epsilon^2C$:
--   $$
--   \bar p_e=u\Big\lfloor\frac{p_e}{u}\Big\rfloor .
--   $$
--   Then
--
--   1. the rounding loses at most $\epsilon C$ in total:
--   $$
--   \sum_{e\in S}p_e\ \le\ \sum_{e\in S}\bar p_e+\epsilon C ;
--   $$
--   2. every rounded size is one of at most $\lfloor 1/\epsilon^2\rfloor+1$ values: $\lfloor p_e/u\rfloor\le\lfloor 1/\epsilon^2\rfloor$.
--
--   In the relaxed decision procedure behind the PTAS of Appendix A.2, the dynamic program packs the rounded large jobs exactly. There are constantly many size classes and constantly many jobs per machine, so it runs in polynomial time. Restoring the true sizes then overshoots each capacity by at most $\epsilon C$.
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (p. 29): PTAS of [21] for WMMS_i; [21] Hochbaum & Shmoys, SIAM J. Comput. 17(3):539-551, 1988, rounding of large jobs in the dual approximation algorithm.

import Mathlib

namespace ChoresWMMS

open Finset

theorem large_jobs_rounding_loss {M : Type} (S : Finset M) (p : M → ℝ) (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε)
    (hcard : (S.card : ℝ) * ε ≤ 1) (hpC : ∀ e ∈ S, p e ≤ C) :
    (∑ e ∈ S, p e ≤ ∑ e ∈ S, ε ^ 2 * C * ⌊p e / (ε ^ 2 * C)⌋₊ + ε * C) ∧
    (∀ e ∈ S, ⌊p e / (ε ^ 2 * C)⌋₊ ≤ ⌊1 / ε ^ 2⌋₊) := by sorry

end ChoresWMMS
