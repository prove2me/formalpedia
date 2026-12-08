-- Prove2me | solution 1 for BOLDSelect.Balance.bold_poisson_misses_allocation_with_positive_probability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T19:39:38.858477+00:00
-- url     : https://prove2.me/submissions/bbac3fa7-ae31-450f-bfbf-69e61947c560

import Theorems.hex_48.hex_3a.Thm_BOLDSelect_Balance_bold_poisson_inconsistent_with_positive_probability

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμpos : ∀ x, 0 < μ x)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω))
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) :
    0 < P {ω | ¬ ∀ x : Fin M, Tendsto (fun n : ℕ => (sampleCount (fun m => X m ω) n x : ℝ) / n)
      atTop (𝓝 (α x))} := by
  set z : Fin M := ⟨0, by omega⟩
  have h := (bold_poisson_inconsistent_with_positive_probability hM P Fam hFam μ hμpos W hW θ0 hθ0
    X hX z).1
  refine lt_of_lt_of_le h (measure_mono ?_)
  intro ω hω hall
  have hb : ∀ n, sampleCount (fun m => X m ω) n z ≤ 1 := hω
  have h0 : Tendsto (fun n : ℕ => (sampleCount (fun m => X m ω) n z : ℝ) / n) atTop (𝓝 0) := by
    have hup : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => ?_) (fun n => ?_)
    · positivity
    · have : (sampleCount (fun m => X m ω) n z : ℝ) ≤ 1 := by exact_mod_cast hb n
      exact div_le_div_of_nonneg_right this (Nat.cast_nonneg _)
  have := tendsto_nhds_unique (hall z) h0
  linarith [hα z]


