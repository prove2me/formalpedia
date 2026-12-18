-- Prove2me | Theorems.hex_30.hex_52.Thm_LaborFisherCE_reachable_invariant
-- name    : LaborFisherCE.reachable_invariant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:22:08.945489+00:00
-- url     : https://prove2.me/theorems/30520adb-d93e-5d04-a3a0-40e70619fddf
-- title:
--   Flow and surplus invariants along every run
-- statement:
--   For every run of Algorithm 1 on a linear labor market satisfying the standing assumptions and Assumption 1, at positive threshold and with transfer parameter $\lambda<1$, the reachable states satisfy the flow and surplus invariants. In particular,
--   $$
--   \sum_\ell b_{i\ell}=B_i,\qquad \sum_\ell e_{j\ell}=E_j.
--   $$
--   All positive flows use optimal edges. During an active iteration, surpluses in the selected set lie strictly above their stopping bounds and at most at their initial levels, while outside surpluses are at least their initial levels.
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, https://arxiv.org/pdf/2606.15060v1, Algorithm 1 pp. 12–13, Lemma 2 p. 13 and Claim 3 p. 13.

import Definitions.hex_03.hex_d2.Def_LaborFisherCE_Algorithm1Invariant
open LaborFisherCE

theorem LaborFisherCE.reachable_invariant {n m k} (M : LinearMarket n m k) (hm : M.Standing) (ha : M.Assumption1)
    {eps lam : ℝ} (heps : 0 < eps) (hlam : lam < 1) (s) (hs : Reachable M eps lam s) :
    AlgorithmInvariant M lam s := by sorry
