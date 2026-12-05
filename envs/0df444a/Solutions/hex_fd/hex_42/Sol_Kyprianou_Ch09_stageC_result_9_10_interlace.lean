-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_interlace
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T07:11:17.993186+00:00
-- url     : https://prove2.me/submissions/49511ff1-0b8e-428b-a517-f410189cc341
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_e3.hex_b7.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence
import Theorems.hex_d1.hex_49.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace
import Theorems.hex_23.hex_af.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_hBernPrimeTier1_of_potentialLaplace
import Theorems.hex_6f.hex_be.Thm_Kyprianou_Ch09_stageC_result_9_10_interlace_ofPotential
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ν : Measure E) [IsProbabilityMeasure ν]
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
      (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
      (Q : ℕ → Polynomial ℝ)
      (hX : Kyprianou.Ch09.B1.SourceModel P X F)
      (hJump : Kyprianou.Ch09.B1.IsJumpMeasureFor P X jumpMeasure)
      (hn : 1 ≤ n) (hq : 0 < q)
      (hmoment : Kyprianou.Ch09.B1.PositiveJumpMoment jumpMeasure n)
      (hExp : Kyprianou.Ch09.B1.ExponentialHorizon ν q e)
      (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily (P.prod ν)
        (Kyprianou.Ch09.B1.expMaximum X e) n Q),
      ∀ t : ℝ, 0 ≤ t → 0 < (Q n).eval t →
        0 < (Q (n - 1)).eval t := by
  intro Ω E _ _ P _ ν _ F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  obtain ⟨a0, d0, νH, κ, ha0, hd0, hνH0, hνHint, hκrep, hident⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence
      P ν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  obtain ⟨U, hU0, hUlap, hUfac⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace
      P ν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
      a0 d0 νH κ ha0 hd0 hνH0 hνHint hκrep hident
  obtain ⟨a0', d0', νH', κ', U', hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_hBernPrimeTier1_of_potentialLaplace
      P ν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
      a0 d0 νH κ ha0 hd0 hνH0 hνHint hκrep hident
      ⟨U, hU0, hUlap, hUfac⟩
  exact Kyprianou.Ch09.stageC_result_9_10_interlace_ofPotential
    P ν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
    ⟨a0', d0', νH', κ', U', hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩
