-- Prove2me | solution 1 for BOLDSelect.Balance.bold_learns_optimality_conditions_of_consistent_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T19:11:36.810941+00:00
-- url     : https://prove2.me/submissions/3d2c098e-3bed-4c47-917b-aa4ad423bd0c

import Theorems.hex_60.hex_46.Thm_BOLDSelect_Balance_bold_total_balance_of_consistent_bernoulli
import Theorems.hex_9c.hex_ee.Thm_BOLDSelect_Balance_bold_individual_balance_of_gaps_bernoulli
import Theorems.hex_6f.hex_9a.Thm_BOLDSelect_Balance_bold_sampling_gaps_of_consistent_bernoulli

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x ∧ μ x < 1)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (w : Fin M → ℕ → ℝ)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    Tendsto (fun n => balanceSum Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar) atTop
        (𝓝 1) ∧
      ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
        Tendsto (fun n => gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar y /
          gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar z) atTop (𝓝 1) := by
  refine ⟨bold_total_balance_of_consistent_bernoulli hM Fam hFam μ hμ hμpos xstar hxstar w hLLN θ0 xs
    hxs hcons, ?_⟩
  exact bold_individual_balance_of_gaps_bernoulli hM Fam hFam μ hμ hμpos xstar hxstar w hLLN θ0 xs
    hxs hcons (bold_sampling_gaps_of_consistent_bernoulli hM Fam hFam μ hμ hμpos xstar hxstar w hLLN
      θ0 xs hxs hcons)


