-- Prove2me | Theorems.hex_12.hex_ac.Thm_BOLDSelect_Balance_pics_on_consistency_event_tendsto_zero
-- name    : BOLDSelect.Balance.pics_on_consistency_event_tendsto_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:22:06.566723+00:00
-- url     : https://prove2.me/theorems/12ac278c-c8cd-5a15-835a-2620d27b6aae
-- title:
--   On the consistency event, the probability of incorrect selection tends to $0$
-- statement:
--   On the event that every alternative is sampled infinitely often, the probability of incorrect selection tends to zero. This holds for any measurable allocation rule whose observations obey the strong law of large numbers.
--
--   Let $\{W^k_x\}$ be measurable observations of $M$ alternatives and let $x^0,x^1,\dots$ be measurable allocation decisions. Write $N^n_x$ for the sample counts and $\theta^n_x$ for the sample means, with an arbitrary initial value $\theta^0_x$ while $N^n_x=0$. Let $x^*$ be the unique best alternative, $\mu_x<\mu_{x^*}$ for $x\ne x^*$, and assume that almost surely $\frac1k\sum_{j<k}W^j_x\to\mu_x$ for every $x$. Let
--
--   $$
--   C=\{N^n_x\to\infty\ \text{for every } x\}
--   $$
--
--   be the consistency event of Theorem 1 (p. 3374). Then
--
--   $$
--   \lim_{n\to\infty}\mathbb P\big(\{x^*\notin\arg\max_x\theta^n_x\}\cap C\big)=0 .
--   $$
--
--   No consistency assumption is made. The statement localises the probability of incorrect selection (p. 3369): asymptotically, every bit of it that does not vanish must come from the complement of $C$, the event on which some alternative is sampled only finitely often. For Poisson BOLD, where the probability of incorrect selection stays bounded away from zero, this identifies the failure of consistency as its only source.
--
--   **Formalization Note** The decisions `X n` and the observations are assumed measurable. The event $C$ is then measurable, because each count is nondecreasing in $n$, so $N^n_x\to\infty$ iff for every $K$ some $N^n_x\ge K$. The measure only needs to be finite.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2: probability of incorrect selection P(x^{*,n} != x^*), p. 3369; Section 4: Theorem 1 (consistency), p. 3374

import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem pics_on_consistency_event_tendsto_zero {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    (W : Fin M → ℕ → Ω → ℝ) (hWm : ∀ x k, Measurable (W x k))
    (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n)) (θ0 : Fin M → ℝ)
    (μ : Fin M → ℝ) (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hlln : ∀ᵐ ω ∂P, ∀ x : Fin M,
      Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, W x j ω) / (k : ℝ)) atTop (𝓝 (μ x))) :
    Tendsto (fun n => P ({ω | xstar ∉
      argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)} ∩
      {ω | ∀ x : Fin M, Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop}))
      atTop (𝓝 0) := by sorry

end BOLDSelect.Balance
