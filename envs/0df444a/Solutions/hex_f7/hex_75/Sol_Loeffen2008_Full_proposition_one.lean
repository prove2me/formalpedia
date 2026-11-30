-- Prove2me | solution 1 for Loeffen2008.Full.proposition_one
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:26:00.019601+00:00
-- url     : https://prove2.me/submissions/a651cf97-8bc1-4b0f-89d8-976e1e34cf2d

import Theorems.hex_f1.hex_4a.Thm_Loeffen2008_Full_positive_barrier_below_value
import Theorems.hex_35.hex_61.Thm_Loeffen2008_Full_zero_barrier_boundary_value
import Theorems.hex_50.hex_1a.Thm_AvramDividend_Classical_barrierStrategy_isDividendStrategy_nonnegative_barrier
import Theorems.hex_94.hex_fd.Thm_AvramDividend_Classical_barrierStrategy_payment_feasible_nonnegative_barrier
import Theorems.hex_fb.hex_95.Thm_AvramDividend_Classical_barrierStrategy_above_value_of_boundary
import Theorems.hex_e6.hex_bc.Thm_AvramDividend_Classical_barrier_strategy_value_zero_all_capital_of_boundary
import Theorems.hex_e2.hex_6c.Thm_AvramDividend_Classical_barrierValue_at_positive_barrier_eq_deriv_ratio
import Theorems.hex_3f.hex_19.Thm_AvramDividend_Classical_scaleDeriv_nonneg
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0)) :
    ∀ a x : ℝ, 0 ≤ a → 0 ≤ x →
      IsAdmissible X x (barrierStrategy X x a) ∧
      dividendValue X q x (barrierStrategy X x a) = ENNReal.ofReal (barrierValue W a x) := by
  intro a x ha hx
  refine ⟨⟨barrierStrategy_isDividendStrategy_nonnegative_barrier X x a hx ha,
    barrierStrategy_payment_feasible_nonnegative_barrier X x a hx ha⟩, ?_⟩
  rcases eq_or_lt_of_le ha with hzero | hpos
  · subst a
    obtain ⟨hn, hb⟩ := Loeffen2008.Full.zero_barrier_boundary_value X hX hcomplete q hq W hW hreg
    exact barrier_strategy_value_zero_all_capital_of_boundary X q W hb hn x hx
  · by_cases hxa : x ≤ a
    · exact Loeffen2008.Full.positive_barrier_below_value X hX hcomplete q hq W hW hreg a x hpos hx hxa
    · apply barrierStrategy_above_value_of_boundary X q W a x ha (lt_of_not_ge hxa)
      · exact Loeffen2008.Full.positive_barrier_below_value X hX hcomplete q hq W hW hreg a a hpos ha le_rfl
      · rw [barrierValue_at_positive_barrier_eq_deriv_ratio W a hpos]
        exact div_nonneg (hW.2.1 a ha) (scaleDeriv_nonneg X q W hW a hpos)
