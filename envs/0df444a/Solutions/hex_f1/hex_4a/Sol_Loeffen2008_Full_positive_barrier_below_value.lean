-- Prove2me | solution 1 for Loeffen2008.Full.positive_barrier_below_value
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:34:24.440321+00:00
-- url     : https://prove2.me/submissions/d216d815-a5e9-452c-b073-8e7ddc5f2443

import Theorems.hex_71.hex_27.Thm_Loeffen2008_Full_dividendValue_barrierStrategy_upExit_split
import Theorems.hex_60.hex_fb.Thm_Loeffen2008_Full_general_positive_exit_ratio
import Theorems.hex_bb.hex_c5.Thm_Loeffen2008_Full_positive_reflected_boundary_ratio
import Theorems.hex_ca.hex_ca.Thm_AvramDividend_Classical_chat04_twoSidedExitExpectation_eq_corrected
import Theorems.hex_11.hex_b5.Thm_AvramDividend_Classical_barrierValue_self_eq_barrierSupValue
import Theorems.hex_5a.hex_aa.Thm_AvramDividend_Classical_ennreal_scale_ratio_cancel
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
    ∀ a x : ℝ, 0 < a → 0 ≤ x → x ≤ a →
      dividendValue X q x (barrierStrategy X x a) = ENNReal.ofReal (barrierValue W a x) := by 
  intro a x ha hx hxa
  obtain ⟨hWa, he⟩ := Loeffen2008.Full.general_positive_exit_ratio
    X hX hcomplete q hq W hW hreg a x ha hx hxa
  obtain ⟨hd, hb⟩ := Loeffen2008.Full.positive_reflected_boundary_ratio
    X hX hcomplete q hq W hW hreg a ha
  have hs := Loeffen2008.Full.dividendValue_barrierStrategy_upExit_split X q hq a x ha hx hxa
  change dividendValue X q x (barrierStrategy X x a) =
    twoSidedExitExpectationCorrected X q a x *
      dividendValue X q a (barrierStrategy X a a) at hs
  rw [← chat04_twoSidedExitExpectation_eq_corrected X q a x,
    he, barrierValue_self_eq_barrierSupValue X q a, hb] at hs
  have hv := ennreal_scale_ratio_cancel (W x) (W a) (deriv W a) (hW.2.1 x hx) hWa hd
  rw [hv] at hs
  simpa [barrierValue, scaleDeriv, divE, not_lt.mpr hx, hxa, ne_of_gt ha] using hs
