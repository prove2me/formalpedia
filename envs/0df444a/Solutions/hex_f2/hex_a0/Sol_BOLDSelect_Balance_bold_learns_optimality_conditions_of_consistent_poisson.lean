-- Prove2me | solution 1 for BOLDSelect.Balance.bold_learns_optimality_conditions_of_consistent_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T19:09:39.193174+00:00
-- url     : https://prove2.me/submissions/1f16013b-6348-4476-a884-fda53c49311c

import Theorems.hex_44.hex_a6.Thm_BOLDSelect_Balance_bold_total_balance_of_consistent_poisson
import Theorems.hex_a6.hex_c0.Thm_BOLDSelect_Balance_bold_individual_balance_of_gaps_poisson
import Theorems.hex_41.hex_b4.Thm_BOLDSelect_Balance_bold_sampling_gaps_of_consistent_poisson

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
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
  refine ⟨bold_total_balance_of_consistent_poisson hM Fam hFam μ hμ hμpos xstar hxstar w hLLN θ0 xs
    hxs hcons, ?_⟩
  exact bold_individual_balance_of_gaps_poisson hM Fam hFam μ hμ hμpos xstar hxstar w hLLN θ0 xs
    hxs hcons (bold_sampling_gaps_of_consistent_poisson hM Fam hFam μ hμ hμpos xstar hxstar w hLLN
      θ0 xs hxs hcons)


