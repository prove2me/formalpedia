-- Prove2me | Theorems.hex_11.hex_4b.Thm_BOLDSelect_Balance_gammaRate_bounded_of_frozen
-- name    : BOLDSelect.Balance.gammaRate_bounded_of_frozen
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:08:17.062226+00:00
-- url     : https://prove2.me/theorems/114bd1ed-3a04-5c07-a63a-b6eed644581d
-- title:
--   $\Gamma$ against a frozen alternative stays bounded
-- statement:
--   Work under the parameter-space convention of the paper. Let $(N^n,\theta^n)$ be a sequence of states, and let $s,z$ be alternatives with $\mu_s\in(a_s,b_s)$. Suppose that:
--
--   1. eventually $N^n_z=K$ and $\theta^n_z=p$ for some $p\in\Theta_z$, so that $z$ is frozen;
--   2. $\theta^n_s\in\Theta_s$ for all $n$, and $\theta^n_s\to\mu_s$.
--
--   Then there is a finite constant $C$ such that, for all large $n$,
--
--   $$\Gamma^n_{s,z}=N^n_s\,I_s(u^n_{s,z};\theta^n_s)+N^n_z\,I_z(u^n_{s,z};\theta^n_z)\le C .$$
--
--   This bound holds whatever the value of the frozen mean $p$. It is the statement in the proof of Theorem 1 (§4) that $\Gamma^n_{x^{*,n},z}$ is bounded from above for an alternative $z$ sampled only finitely often. Combined with $\Gamma^n_{s,y}\to\infty$ for alternatives sampled infinitely often, it shows that the minimisation (13) eventually prefers frozen alternatives.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3 p. 3372 eq. (11); §4 p. 3374, proof of Theorem 1 ($\Gamma^n_{x^{*,n},z}$ bounded)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem gammaRate_bounded_of_frozen {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (s z : Fin M) (hμs : μ s ∈ Ioo (a s) (b s))
    (p : ℝ) (hp : p ∈ Θ z) (K : ℕ)
    (hNz : ∀ᶠ n in atTop, N n z = K) (hθz : ∀ᶠ n in atTop, θ n z = p)
    (hθs : ∀ n, θ n s ∈ Θ s) (hθsl : Tendsto (fun n => θ n s) atTop (𝓝 (μ s))) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n in atTop, gammaRate Fam (N n) (θ n) s z ≤ C := by sorry

end BOLDSelect.Balance
