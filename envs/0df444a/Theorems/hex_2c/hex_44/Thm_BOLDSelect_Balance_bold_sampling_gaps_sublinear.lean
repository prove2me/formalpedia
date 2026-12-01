-- Prove2me | Theorems.hex_2c.hex_44.Thm_BOLDSelect_Balance_bold_sampling_gaps_sublinear
-- name    : BOLDSelect.Balance.bold_sampling_gaps_sublinear
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T00:09:50.600946+00:00
-- url     : https://prove2.me/theorems/2c44e1bd-c5ce-5a38-867f-bcc0a33b6ae8
-- title:
--   BOLD samples every suboptimal alternative with $o(n)$ gaps, a.s.
-- statement:
--   Let Assumptions 1–4 hold, let the observations $W^k_x$ be independent with laws $F_x=\mathrm{Fam}_x(\mu_x)$, let the true means be distinct with a unique best alternative $x^*$, and let $(x^n)$ be the allocation produced by BOLD (Figure 1). Then, almost surely, the gaps between consecutive samples of each suboptimal alternative are sublinear. That is, for every $z\neq x^*$ and every $\varepsilon>0$, for all sufficiently large $n$ there is a stage $t$ with
--   $$
--   (1-\varepsilon)\,n\le t\le n\qquad\text{and}\qquad x^t=z .
--   $$
--
--   The paper's proof of Theorem 4 bounds, for a fixed $z\ne x^*$, both the number of samples of $x^*$ and the number of samples of any other $y\ne z$ taken between two consecutive samples of $z$ by $O(\sqrt{n\log\log n})$. The present statement is the weaker consequence that these gaps are $o(n)$, which is all the balance argument for Theorem 4 needs.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, discussion of the proof of Theorem 4, p. 3375 (bullets: samples of x* and of any y != z between two samples of a fixed z != x* are O(sqrt(n loglog n)))

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

/-- Sublinear sampling gaps (p. 3375): almost surely, every suboptimal alternative is sampled in
every window `[(1-ε)n, n]` for all large `n`. -/
theorem bold_sampling_gaps_sublinear
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hA4 : Assumption4 Fam)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∀ z : Fin M, z ≠ xstar → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∃ t : ℕ, (1 - ε) * (n : ℝ) ≤ t ∧ t ≤ n ∧ X t ω = z := by sorry

end BOLDSelect.Balance
