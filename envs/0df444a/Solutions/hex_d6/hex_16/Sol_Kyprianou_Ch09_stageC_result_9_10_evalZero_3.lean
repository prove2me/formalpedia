-- Prove2me | solution 3 for Kyprianou.Ch09.stageC_result_9_10_evalZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T01:52:04.322158+00:00
-- url     : https://prove2.me/submissions/1c5d4851-8de5-43a9-bf7d-3e3c2ffdcf9c

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_d2.hex_5e.Thm_Kyprianou_Ch09_stageC_result_9_9
import Theorems.hex_c8.hex_f5.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface_ofAppell
import Theorems.hex_04.hex_90.Thm_Kyprianou_Ch09_AppellLane_evalZeroOfUpperTail
import Theorems.hex_e8.hex_2c.Thm_Kyprianou_Ch09_AppellLane_smallRunningSup_ne_zero
import Theorems.hex_9f.hex_1d.Thm_Kyprianou_Ch09_AppellLane_finiteWeakContact

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch09
open scoped NNReal ENNReal Topology

theorem solution :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
    (Q : ℕ → Polynomial ℝ)
    (hX : B1.SourceModel P X F)
    (hJump : B1.IsJumpMeasureFor P X jumpMeasure)
    (hn : 1 ≤ n) (hq : 0 < q)
    (hmoment : B1.PositiveJumpMoment jumpMeasure n)
    (hExp : B1.ExponentialHorizon ν q e)
    (hQ : B1.AppellPolynomialFamily (P.prod ν)
      (B1.expMaximum X e) n Q),
    (Q n).eval 0 ≤ 0 := by
  intro Ω E mΩ mE P iP ν iν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  have hLaw := stageC_result_9_10_whBernsteinMoments_rep_pathSupAtLawInterface_ofAppell
    P ν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  have ⟨hqi, htail⟩ := hExp.resolve_left (fun h => hq.ne' h.1)
  have hrc0 : ∀ᵐ w ∂P, ContinuousAt (fun s : ℝ≥0 => X s w) 0 ∧ X 0 w = 0 := by
    filter_upwards [hX.1.cadlag_ae] with w hw
    have he : Set.Ici (0 : ℝ≥0) = Set.univ := by ext t; simp
    refine ⟨?_, by rw [hX.1.start_zero]⟩
    rw [← continuousWithinAt_univ, ← he]
    exact (hw 0).1
  refine Kyprianou.Ch09.AppellLane.evalZeroOfUpperTail (P.prod ν)
    (B1.expMaximum X e) (Q n).eval hLaw.1 hLaw.2.1 ?_
    (Q n).continuous (hQ.2.2 n hn le_rfl).1 (hQ.2.2 n hn le_rfl).2 ?_
  · intro a ha
    exact Kyprianou.Ch09.AppellLane.smallRunningSup_ne_zero P ν X e q hq hrc0 htail a ha
  · intro a ha
    have hi := stageC_result_9_9 P ν F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ a 0 ha
    unfold B1.appellCandidateValue at hi
    simp only [zero_add] at hi
    rw [← hi]
    apply integral_nonneg_of_ae
    filter_upwards [hX.1.cadlag_ae] with w hw
    rcases hs : B1.firstWeakAbove X a w with _ | t
    · exact le_rfl
    · have hc := Kyprianou.Ch09.AppellLane.finiteWeakContact
        (fun s => X s w) a t (hw t).1 hs
      exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (ha.le.trans hc) _)
