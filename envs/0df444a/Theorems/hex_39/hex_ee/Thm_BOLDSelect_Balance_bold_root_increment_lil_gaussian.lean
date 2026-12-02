-- Prove2me | Theorems.hex_39.hex_ee.Thm_BOLDSelect_Balance_bold_root_increment_lil_gaussian
-- name    : BOLDSelect.Balance.bold_root_increment_lil_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:49:04.733385+00:00
-- url     : https://prove2.me/theorems/39ee0ff0-7ae6-557c-8c2a-a119aef4d55c
-- title:
--   Normal case under BOLD: $|u^{n+m}-u^n|=O(\sqrt{\log\log n/n})$ for $m=O(\sqrt{n\log\log n})$
-- statement:
--   For normal sampling distributions under BOLD, the solutions of (10) move by only $O(\sqrt{\log\log n/n})$ over windows of length $O(\sqrt{n\log\log n})$, almost surely. This is the second bullet of the source's proof outline of Theorem 3.
--
--   Let $M>2$ alternatives have normal sampling distributions $F_x=\mathcal N(\mu_x,\lambda_x^2)$, $\lambda_x^2>0$, with distinct means. Run BOLD (Figure 1) on independent samples, with arbitrary initial estimates $\theta^0$. Let $u^n_{x,y}$ be the solution of (10) between $\theta^n_x$ and $\theta^n_y$, computed from the time-$n$ sample sizes and sample means. Then, almost surely, the following holds for every $K\ge0$. There is a constant $C$ (depending on the sample path and on $K$) such that for all sufficiently large $n$, every $m\le K\sqrt{n\log\log n}$ and all alternatives $x,y$,
--
--   $$
--   |u^{n+m}_{x,y}-u^n_{x,y}|\le C\sqrt{\frac{\log\log n}{n}} .
--   $$
--
--   This is the statement on p. 3375 of the source: "For any $m\sim O(\sqrt{n\log\log n})$, it follows that $|u^n_{x^*,x}-u^{n+m}_{x^*,x}|=O(\sqrt{\log\log n/n})$". It is proved here for normal sampling distributions (the case of Chen and Ryzhov 2019b) and for all pairs $x,y$.
--
--   **Formalization Note** The normal family is $\mathrm{Fam}_x(\theta)=\mathcal N(\theta,s_x)$ with `s x ≠ 0`. Solutions of (10) are `root`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, proof outline of Theorem 3, p. 3375 (second bullet: for any m ~ O(sqrt(n loglog n)), |u^n_{x*,x} - u^{n+m}_{x*,x}| = O(sqrt(loglog n / n))); equation (10), p. 3371; normal case, Chen and Ryzhov (2019b), cited p. 3375

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_root_increment_lil_gaussian
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (m : ℝ) ≤ K * Real.sqrt (n * Real.log (Real.log n)) → ∀ x y,
      |root Fam (sampleCount (fun m => X m ω) (n + m))
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) (n + m)) x y -
        root Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) x y|
        ≤ C * Real.sqrt (Real.log (Real.log n) / n) := by sorry

end BOLDSelect.Balance
