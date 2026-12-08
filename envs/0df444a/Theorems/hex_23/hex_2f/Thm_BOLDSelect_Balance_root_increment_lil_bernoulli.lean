-- Prove2me | Theorems.hex_23.hex_2f.Thm_BOLDSelect_Balance_root_increment_lil_bernoulli
-- name    : BOLDSelect.Balance.root_increment_lil_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:03:22.645883+00:00
-- url     : https://prove2.me/theorems/232f5067-fba7-5486-91a1-49e44df38bd8
-- title:
--   Bernoulli: the BOLD root moves by $O(\sqrt{\log\log n/n})$ over $O(\sqrt{n\log\log n})$ steps
-- statement:
--   For Bernoulli sampling distributions, adding $m=O(\sqrt{n\log\log n})$ samples changes the solution of equation (10) by only $O(\sqrt{\log\log n/n})$ on the log-odds scale, almost surely. This holds along any allocation sequence in which both alternatives have been sampled a linear number of times.
--
--   Let every alternative have Bernoulli outputs with true success probabilities $\mu_z\in(0,1)$. Let the observations $W_{z,k}$ be mutually independent with $W_{z,k}\sim\mathrm{Bernoulli}(\mu_z)$. For an allocation sequence $x^0,x^1,\dots$, let $N^n_z$ be the number of samples of $z$ among the first $n$ and $\theta^n_z$ the corresponding sample mean, with an arbitrary initial value $\theta^0_z$. Let $u^n_{x,y}$ be the solution of (10) at $(N^n,\theta^n)$, and write $\operatorname{logit}t=\log\frac t{1-t}$. Fix alternatives $x,y$ and constants $c>0$, $K\ge0$.
--
--   Then there is a constant $C$ with the following property. Almost surely, for every allocation sequence, for all sufficiently large $n$ and every $m\ge0$ with
--   $$m\le K\sqrt{n\log\log n},\qquad N^n_x\ge cn,\qquad N^n_y\ge cn,$$
--   we have
--   $$\big|\operatorname{logit}u^{n+m}_{x,y}-\operatorname{logit}u^n_{x,y}\big|\le C\sqrt{\frac{\log\log n}{n}} .$$
--
--   This is the Bernoulli form of the second bullet in the proof outline of Theorem 3 (p. 3375): for any $m\sim O(\sqrt{n\log\log n})$, $|u^n_{x^*,x}-u^{n+m}_{x^*,x}|=O(\sqrt{\log\log n/n})$. It parallels `root_increment_lil_gaussian` for normal outputs. Since the logit is a smooth bijection of $(0,1)$ with derivative bounded away from zero, the same rate holds for $|u^{n+m}_{x,y}-u^n_{x,y}|$ itself.
--
--   **Formalization Note** `ObsArray` encodes the independent observation array, and `root` is the platform's solution of (10). The constant $C$ depends on $\mu_x,\mu_y,c,K$ but not on $\omega$ or on the allocation sequence.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 4, p. 3375, proof outline of Theorem 3, second bullet: for any m ~ O(sqrt(n log log n)), |u^n_(x*,x) - u^(n+m)_(x*,x)| = O(sqrt(log log n / n)); Bernoulli case (pp. 3372-3373), analogue of root_increment_lil_gaussian

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem root_increment_lil_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Fin M → ℝ) (hμ : ∀ z, 0 < μ z ∧ μ z < 1)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (x y : Fin M) (c K : ℝ) (hc : 0 < c) (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ xs : ℕ → Fin M, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (m : ℝ) ≤ K * Real.sqrt (n * Real.log (Real.log n)) →
      c * n ≤ sampleCount xs n x → c * n ≤ sampleCount xs n y →
      |Real.log (root Fam (sampleCount xs (n + m)) (sampleMean θ0 (fun z k => W z k ω) xs (n + m)) x y /
          (1 - root Fam (sampleCount xs (n + m)) (sampleMean θ0 (fun z k => W z k ω) xs (n + m)) x y)) -
        Real.log (root Fam (sampleCount xs n) (sampleMean θ0 (fun z k => W z k ω) xs n) x y /
          (1 - root Fam (sampleCount xs n) (sampleMean θ0 (fun z k => W z k ω) xs n) x y))|
        ≤ C * Real.sqrt (Real.log (Real.log n) / n) := by sorry

end BOLDSelect.Balance
