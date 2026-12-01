-- Prove2me | Theorems.hex_10.hex_ad.Thm_BOLDSelect_Balance_sampleMean_mem
-- name    : BOLDSelect.Balance.sampleMean_mem
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:17:11.873983+00:00
-- url     : https://prove2.me/theorems/10ad96ab-6ee0-582e-af61-a6ef69d1f2a2
-- title:
--   Sample means stay in any interval containing the samples and the initial mean
-- statement:
--   Fix an alternative $x$, an observation path $(w_{x,k})_{k\ge0}$ (the $(k+1)$-th sample of $x$), an allocation sequence $x^0,x^1,\dots$ and an initial value $\theta^0_x$. Let $N^n_x$ be the number of samples of $x$ among stages $0,\dots,n-1$, and let
--
--   $$\theta^n_x=\begin{cases}\theta^0_x,& N^n_x=0,\\[2pt] \dfrac1{N^n_x}\displaystyle\sum_{k<N^n_x}w_{x,k},& N^n_x>0\end{cases}$$
--
--   be the sample mean (p. 3370). If $S\subseteq\mathbb R$ is an interval with $\theta^0_x\in S$ and $w_{x,k}\in S$ for every $k$, then
--
--   $$\theta^n_x\in S\qquad\text{for every }n.$$
--
--   Applied to the parameter interval $\Theta_x$ of the mission's parameter-space convention, this shows that every plug-in rate function $I^n_x=I_x(\cdot;\theta^n_x)$ used by BOLD is the rate function of a member of the family with a genuine parameter, so the regularity of the family on $\Theta_x$ applies along every sample path.
--
--   **Formalization Note** "Interval" is Mathlib's `Set.OrdConnected`, as in the convention `ParameterSpace`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2 p. 3370 (definition of N^n_x and theta^n_x, theta^0_x chosen arbitrarily)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

/-- The sample mean `θ^n_x` lies in any order-connected set (interval) `S` that contains the initial
value `θ^0_x` and every sample `w x k` of alternative `x`. -/
theorem sampleMean_mem {M : ℕ} (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M)
    (x : Fin M) (S : Set ℝ) (hS : S.OrdConnected) (h0 : θ0 x ∈ S) (hw : ∀ k, w x k ∈ S)
    (n : ℕ) : sampleMean θ0 w xs n x ∈ S := by sorry

end BOLDSelect.Balance
