-- Prove2me | Theorems.hex_0e.hex_f9.Thm_BOLDSelect_Balance_sampleMean_ne_mean_of_atomless
-- name    : BOLDSelect.Balance.sampleMean_ne_mean_of_atomless
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:37:23.067488+00:00
-- url     : https://prove2.me/theorems/0ef9120e-0bf3-577f-bac3-aad4592aaadc
-- title:
--   Continuous sampling: sample means a.s. never equal another alternative's mean
-- statement:
--   For continuous (atomless) sampling distributions, a sample mean almost surely never coincides with the true mean of another alternative. This is the pathological event that Assumption 3 is designed to handle.
--
--   Let $W_{x,k}$, $x=1,\dots,M$, $k=0,1,2,\dots$, be independent observations, where $W_{x,k}$ has law $F_x$ (the $(k+1)$-th sample of alternative $x$). Suppose every $F_x$ is atomless: $F_x(\{c\})=0$ for every $c\in\mathbb R$. Let $\mu_1,\dots,\mu_M$ be real numbers, and let the initial estimates satisfy $\theta^0_y\ne\mu_x$ whenever $x\ne y$. Then, almost surely, for every allocation sequence $x^0,x^1,\dots$ (in particular for BOLD), every $n$ and all $x\ne y$,
--
--   $$
--   \theta^n_y\ne\mu_x ,
--   $$
--
--   where $\theta^n_y$ is the sample mean of the first $N^n_y$ observations of $y$ (or $\theta^0_y$ if $N^n_y=0$).
--
--   The source (p. 3374) motivates Assumption 3 as follows: "This assumption is mainly needed for the pathological situation where $\mu_x=\theta^n_y$ for $x\ne y$, which cannot happen with non-zero probability when the sampling distributions are continuous. In the continuous setting, Assumption 3 can be omitted entirely". The theorem proves the probabilistic part of this remark. It holds uniformly over all allocation rules, because the exceptional null set does not depend on the allocation.
--
--   **Formalization Note** "Continuous" is formalised as atomless: every singleton has probability zero. The observation array is `ObsArray`, and sample means are `sampleMean`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, discussion of Assumption 3, p. 3374 ('the pathological situation where mu_x = theta^n_y for x != y, which cannot happen with non-zero probability when the sampling distributions are continuous').

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem sampleMean_ne_mean_of_atomless {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (hF : ∀ x c, F x {c} = 0) (μ : Fin M → ℝ) (θ0 : Fin M → ℝ)
    (hθ0 : ∀ x y, x ≠ y → θ0 y ≠ μ x) :
    ∀ᵐ ω ∂P, ∀ xs : ℕ → Fin M, ∀ n x y, x ≠ y →
      sampleMean θ0 (fun z k => W z k ω) xs n y ≠ μ x := by sorry

end BOLDSelect.Balance
