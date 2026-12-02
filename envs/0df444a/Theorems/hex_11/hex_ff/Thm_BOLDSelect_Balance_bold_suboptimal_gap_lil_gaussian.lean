-- Prove2me | Theorems.hex_11.hex_ff.Thm_BOLDSelect_Balance_bold_suboptimal_gap_lil_gaussian
-- name    : BOLDSelect.Balance.bold_suboptimal_gap_lil_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:28:50.798999+00:00
-- url     : https://prove2.me/theorems/11ffe0cd-6dd5-5c59-85b1-d0f282948a0c
-- title:
--   Normal BOLD: gaps between samples of a suboptimal $z$ are $O(\sqrt{n\log\log n})$ a.s.
-- statement:
--   Normal case of the first bullet in the proof outline of Theorem 4 (p. 3375). For a fixed suboptimal $z$, the number of time stages between two consecutive samples of $z$ is almost surely $O(\sqrt{n\log\log n})$. In particular, the samples of $x^*$, and of every $y\neq z$, taken between two samples of $z$ are each $O(\sqrt{n\log\log n})$.
--
--   Let $F_x=\mathcal N(\theta,\lambda_x^2)$ with known variances $\lambda_x^2>0$, and let $M>2$. The true means $\mu_x$ are distinct, with unique best alternative $x^*$. Let $x^0,x^1,\dots$ be a run of BOLD (Figure 1) on independent observations $W_{x,k}\sim\mathcal N(\mu_x,\lambda_x^2)$, from an arbitrary initial vector $\theta^0$.
--
--   Then, almost surely, for every $z\neq x^*$ there is a constant $K$ with the following property. For all sufficiently large $t_0$, if $z$ is sampled at stage $t_0$ and $t_1>t_0$ is such that $z$ is not sampled at any stage strictly between $t_0$ and $t_1$, then
--   $$
--   t_1-t_0\le K\sqrt{t_0\log\log t_0}.
--   $$
--
--   This is the normal-distribution instance of the $O(\sqrt{n\log\log n})$ gap bounds that the paper's proof of Theorem 4 rests on. The analogous bound for the gaps of $x^*$ is `bold_optimal_gap_bounded_gaussian_ae`, which in the normal case is even $O(1)$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, proof outline of Theorem 4, p. 3375 (bullets: number of samples of x* and of any y != z between two samples of z is O(sqrt(n loglog n))); normal case of Chen and Ryzhov (2019b), cited p. 3375.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_suboptimal_gap_lil_gaussian
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∀ z, z ≠ xstar → ∃ K : ℝ, ∀ᶠ t0 : ℕ in atTop, ∀ t1 : ℕ,
      X t0 ω = z → t0 < t1 → (∀ t, t0 < t → t < t1 → X t ω ≠ z) →
      (t1 : ℝ) - t0 ≤ K * Real.sqrt (t0 * Real.log (Real.log t0)) := by sorry

end BOLDSelect.Balance
