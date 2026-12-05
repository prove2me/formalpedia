-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.infimumReflectedUpperStoppingTimeWithPastNullSetsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:31:59.513282+00:00
-- url     : https://prove2.me/submissions/f903030b-a371-48c7-b1b8-5a61e3235507

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_31.hex_c4.Thm_Kyprianou_Ch08_StageB_reflectedInfStrictClockCountablePairsV1
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.OuterMeasure.AE

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) [F.IsRightContinuous]
    (X : ℝ≥0 → Ω → ℝ) (x a : ℝ) (ha : 0 < a)
    (hPast : ∀ s t, s ≤ t → Measurable[F t] (X s))
    (hNull : ∀ t A, P A = 0 → MeasurableSet[F t] A)
    (hPaths : ∀ᵐ ω ∂P, (∀ t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) ∧
      (∀ t, BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = X s ω})) :
    MeasureTheory.IsStoppingTime F (reflectedInfExit X x a) := by
  classical
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Countable S := hSc.to_subtype
  obtain ⟨_, hRec⟩ := reflectedInfStrictClockCountablePairsV1 S hSd x a ha
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  let J := {s : S // 0 < s.1 ∧ s.1 < t}
  let K (v : J) := {u : S // u.1 < v.1.1}
  let B : Set Ω := ⋃ v : J, ({ω | a < X v.1.1 ω + x} ∪
    ⋃ u : K v, {ω | a < X v.1.1 ω - X u.1.1 ω})
  let A : Set Ω := {ω | reflectedInfExit X x a ω < (t : WithTop ℝ≥0)}
  have hB : MeasurableSet[F t] B := by
    apply MeasurableSet.iUnion
    intro v
    have hv := hPast _ _ v.2.2.le
    refine (measurableSet_lt measurable_const (hv.add_const x)).union ?_
    apply MeasurableSet.iUnion
    intro u
    exact measurableSet_lt measurable_const (hv.sub (hPast _ _ (u.2.trans v.2.2).le))
  have hEq : A =ᵐ[P] B := by
    filter_upwards [hPaths] with ω hω
    apply propext
    change reflectedInfExit X x a ω < (t : WithTop ℝ≥0) ↔ ω ∈ B
    have hD := hRec (fun s => X s ω) hω.1 hω.2
    let C (v : S) : WithTop ℝ≥0 :=
      if 0 < v.1 ∧ (a < X v.1 ω + x ∨ ∃ u : S, u.1 < v.1 ∧ a < X v.1 ω - X u.1 ω)
      then v.1 else ⊤
    have hClk : reflectedInfExit X x a ω = ⨅ v : S, C v := hD
    rw [hClk, iInf_lt_iff]
    constructor
    · rintro ⟨v, hv⟩
      by_cases hc : 0 < v.1 ∧ (a < X v.1 ω + x ∨ ∃ u : S, u.1 < v.1 ∧ a < X v.1 ω - X u.1 ω)
      · have hvt := WithTop.coe_lt_coe.mp (show (v.1 : WithTop ℝ≥0) < t by simpa only [C, if_pos hc] using hv)
        apply mem_iUnion.mpr
        use (⟨v, hc.1, hvt⟩ : J)
        rcases hc.2 with h | ⟨u, hu, h⟩
        · exact Or.inl h
        · exact Or.inr (mem_iUnion.mpr ⟨⟨u, hu⟩, h⟩)
      · exact ((not_lt_of_ge le_top) (by simpa only [C, if_neg hc] using hv)).elim
    · intro hw
      obtain ⟨v, hv⟩ := mem_iUnion.mp hw
      have hv' : a < X v.1.1 ω + x ∨ ∃ u : S, u.1 < v.1.1 ∧ a < X v.1.1 ω - X u.1 ω := by
        rcases hv with h | h
        · exact Or.inl h
        · obtain ⟨u, hu⟩ := mem_iUnion.mp h
          exact Or.inr ⟨u.1, u.2, hu⟩
      refine ⟨v.1, ?_⟩
      have hc : 0 < v.1.1 ∧
          (a < X v.1.1 ω + x ∨ ∃ u : S, u.1 < v.1.1 ∧ a < X v.1.1 ω - X u.1 ω) :=
        ⟨v.2.1, hv'⟩
      change C v.1 < (t : WithTop ℝ≥0)
      rw [show C v.1 = (v.1.1 : WithTop ℝ≥0) from if_pos hc]
      exact WithTop.coe_lt_coe.mpr v.2.2
  have hN := hNull t (symmDiff B A) (measure_symmDiff_eq_zero_iff.mpr hEq.symm)
  simpa only [symmDiff_symmDiff_cancel_left] using hB.symmDiff hN
