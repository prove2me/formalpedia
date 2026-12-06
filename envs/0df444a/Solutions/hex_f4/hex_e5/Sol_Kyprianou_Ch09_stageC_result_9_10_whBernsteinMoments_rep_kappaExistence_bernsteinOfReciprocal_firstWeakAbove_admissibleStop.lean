-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_firstWeakAbove_admissibleStop
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T17:46:04.960216+00:00
-- url     : https://prove2.me/submissions/2abe2f60-b4c3-4077-8c7c-a12c620fccb3

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_21.hex_22.Thm_Kyprianou_Ch03_entranceHit_firstEntranceIsStoppingTime
import Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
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
      ∀ a : ℝ, Kyprianou.Ch09.B1.AdmissibleStop F (Kyprianou.Ch09.B1.firstWeakAbove X a) := by
  intro Ω E _ _ P _ ν _ F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ a
  -- representatives of the entrance/hitting times, by classical choice
  let repE : Ω → ℝ≥0 := fun ω =>
    if h : Kyprianou.Ch03.firstEntranceTime X (Set.Ici a) ω ≠ ⊤ then
      (WithTop.ne_top_iff_exists.mp h).choose
    else 0
  let repH : Ω → ℝ≥0 := fun ω =>
    if h : Kyprianou.Ch03.firstHittingTime X (Set.Ici a) ω ≠ ⊤ then
      (WithTop.ne_top_iff_exists.mp h).choose
    else 0
  have hE : ∀ ω, Kyprianou.Ch03.firstEntranceTime X (Set.Ici a) ω != ⊤ →
      Kyprianou.Ch03.firstEntranceTime X (Set.Ici a) ω = (repE ω : WithTop ℝ≥0) := by
    intro ω h
    rw [bne_iff_ne] at h
    show Kyprianou.Ch03.firstEntranceTime X (Set.Ici a) ω =
      ((if h' : Kyprianou.Ch03.firstEntranceTime X (Set.Ici a) ω ≠ ⊤ then
        (WithTop.ne_top_iff_exists.mp h').choose else 0 : ℝ≥0) : WithTop ℝ≥0)
    rw [dif_pos h]
    exact (WithTop.ne_top_iff_exists.mp h).choose_spec.symm
  have hH : ∀ ω, Kyprianou.Ch03.firstHittingTime X (Set.Ici a) ω != ⊤ →
      Kyprianou.Ch03.firstHittingTime X (Set.Ici a) ω = (repH ω : WithTop ℝ≥0) := by
    intro ω h
    rw [bne_iff_ne] at h
    show Kyprianou.Ch03.firstHittingTime X (Set.Ici a) ω =
      ((if h' : Kyprianou.Ch03.firstHittingTime X (Set.Ici a) ω ≠ ⊤ then
        (WithTop.ne_top_iff_exists.mp h').choose else 0 : ℝ≥0) : WithTop ℝ≥0)
    rw [dif_pos h]
    exact (WithTop.ne_top_iff_exists.mp h).choose_spec.symm
  have hbridge : ProbabilityTheory.IsLevyProcess X P :=
    Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
      P X hX.1
  have hstop : IsStoppingTime F (Kyprianou.Ch03.firstEntranceTime X (Set.Ici a)) :=
    Kyprianou.Ch03.entranceHit_firstEntranceIsStoppingTime P F X hbridge hX.2.1
      (Set.Ici a) (Or.inr isClosed_Ici) repE repH hE hH
  -- transport: firstWeakAbove is the entrance time of Ici a
  have hτ : Kyprianou.Ch09.B1.firstWeakAbove X a =
      Kyprianou.Ch03.firstEntranceTime X (Set.Ici a) := by
    funext ω
    unfold Kyprianou.Ch09.B1.firstWeakAbove Kyprianou.Ch03.firstEntranceTime
    congr 1
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, by simpa using hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, by simpa using hs, rfl⟩
  intro t
  have hset : {ω : Ω | Kyprianou.Ch09.B1.firstWeakAbove X a ω ≤ (t : WithTop ℝ≥0)} =
      {ω : Ω | Kyprianou.Ch03.firstEntranceTime X (Set.Ici a) ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    rw [hτ]
  rw [hset]
  exact hstop t
