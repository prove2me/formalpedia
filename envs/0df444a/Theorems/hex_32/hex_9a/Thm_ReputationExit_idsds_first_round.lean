-- Prove2me | Theorems.hex_32.hex_9a.Thm_ReputationExit_idsds_first_round
-- name    : ReputationExit.idsds_first_round
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:01:18.3581+00:00
-- url     : https://prove2.me/theorems/329a5c26-c2d6-5bf4-92de-b27f293d1960
-- title:
--   First round of IDSDS: dominant attack and dominant abstention
-- statement:
--   Consider the regime-change global game of Section 5 at noise level $\varsigma>0$ satisfying Assumption 3, with a cost $c>0$ of a failed attack. Let $F_\theta(\cdot\mid x)$ be the posterior CDF of the regime's strength given the signal $x$. Every attack profile $\pi$ that survives the first round of iterated deletion of strictly dominated strategies satisfies, at every signal $x$:
--
--   1. if $F_\theta(0\mid x)>\dfrac{c}{1+c}$, then $\pi(x)=1$ (attacking is strictly dominant);
--   2. if $F_\theta(1\mid x)<\dfrac{c}{1+c}$, then $\pi(x)=0$ (abstaining is strictly dominant).
--
--   This is the first step of the iterated-dominance argument behind Proposition 5 (proof on p. 35 of the source, following Frankel, Morris and Pauzner 2003). The dominance regions $(-\infty,0)$ and $[1,\infty)$ make attacking dominant at signals that make a weak regime likely enough, and abstaining dominant at signals that make a strong regime likely enough. The iteration then starts from these two regions.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proof of Proposition 5, p. 35 (dominance regions [−∞,0) and (1,∞], iterated deletion as in Frankel et al. 2003, Theorem 1)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter

theorem idsds_first_round (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    {c : ℝ} (hc : 0 < c) (π : AttackProfile) (hπ : π ∈ G.undominated ς c 1) (x : ℝ) :
    (c / (1 + c) < G.condCdfTheta ς x 0 → π.1 x = 1) ∧
    (G.condCdfTheta ς x 1 < c / (1 + c) → π.1 x = 0) := by sorry
