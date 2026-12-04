-- Prove2me | solution 1 for driftRegimesFromWholePathBoundsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:19:24.371489+00:00
-- url     : https://prove2.me/submissions/f7781e70-d4c4-432d-97e5-1d4f7d58c2fe

import Theorems.hex_b1.hex_9f.Thm_Kyprianou_Ch07_driftingOscillatingIntegralTrichotomy
import Theorems.hex_62.hex_99.Thm_markedClockCountableRightEvaluation
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open Kyprianou.Ch06 Kyprianou.Ch07
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hNot : ¬ ∀ᵐ w ∂P, Monotone (fun t : NNReal => -X t w)) :
    let U (w : Omega) := BddAbove (range (fun t => X t w))
    let D (w : Omega) := BddBelow (range (fun t => X t w))
    ((∀ᵐ w ∂P, U w) → DriftsToNegInfinity P X) ∧
      ((∀ᵐ w ∂P, ¬ U w) → 0 < P {w | D w} → DriftsToPosInfinity P X) ∧
      ((∀ᵐ w ∂P, ¬ U w) → (∀ᵐ w ∂P, ¬ D w) → OscillatesAtInfinity P X) := by
  dsimp only
  classical
  let U (w : Omega) := BddAbove (range (fun t => X t w))
  let D (w : Omega) := BddBelow (range (fun t => X t w))
  have hNT : IsNontrivialLevyProcess P X := by
    by_contra! h
    unfold IsNontrivialLevyProcess at h
    push Not at h
    obtain ⟨D,hD,eval,_,heval⟩ := markedClockCountableRightEvaluation
    letI : Countable D := hD.to_subtype
    have ha (t : D) : ∀ᵐ w ∂P, X t w = 0 :=
      (measure_eq_zero_iff_ae_notMem.mp (h t)).mono (fun _ hw => not_not.mp hw)
    apply hNot
    filter_upwards [hX.2.2.2.2,ae_all_iff.mpr ha] with w hw hz
    have hAll (t : NNReal) : X t w = 0 := by
      have hA := heval (fun t => X t w) (fun t => (hw t).1) t
      have hZ := heval (fun _ => (0:ℝ)) (fun _ => continuousWithinAt_const) t
      rw [show (fun q : D => X q w) = (fun _ => (0:ℝ)) from funext hz,hZ] at hA
      exact hA.symm
    intro s t _
    simp [hAll]
  obtain ⟨h1,h2,h3⟩ := driftingOscillatingIntegralTrichotomy P X hX
  have htri : DriftsToNegInfinity P X ∨ DriftsToPosInfinity P X ∨ OscillatesAtInfinity P X := by
    by_cases hn : nonnegativeSignIntegral P X = ⊤
    · by_cases hp : nonpositiveSignIntegral P X = ⊤
      · exact Or.inr (Or.inr (h3 hn hp hNT))
      · exact Or.inr (Or.inl (h2 (lt_top_iff_ne_top.mpr hp)))
    · exact Or.inl (h1 (lt_top_iff_ne_top.mpr hn))
  have compact (s : Bool) : ∀ᵐ w ∂P, ∀ t : NNReal,
      BddAbove ((fun u => if s then X u w else -X u w) '' Icc 0 t) := by
    cases s
    · filter_upwards [hX.2.2.2.2] with w hw
      let f (u : NNReal) := -X u w
      have hr (t : NNReal) : Tendsto f (nhdsWithin t (Ici t)) (nhds (f t)) := (hw t).1.neg
      have hl (t : NNReal) : ∃ l : ℝ, Tendsto f (nhdsWithin t (Iio t)) (nhds l) := by
        rcases (hw t).2 with e | ⟨a,ha⟩
        · subst t; exact ⟨0,by simp⟩
        · exact ⟨-a,ha.neg⟩
      intro t
      obtain ⟨M,hM⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc f hr hl t
      refine ⟨M,?_⟩
      rintro _ ⟨u,hu,rfl⟩
      exact hM ⟨⟨u,hu⟩,rfl⟩
    · filter_upwards [hX.2.2.2.2] with w hw
      let f (u : NNReal) := X u w
      have hr (t : NNReal) : Tendsto f (nhdsWithin t (Ici t)) (nhds (f t)) := (hw t).1
      have hl (t : NNReal) : ∃ l : ℝ, Tendsto f (nhdsWithin t (Iio t)) (nhds l) := by
        rcases (hw t).2 with e | ha
        · subst t; exact ⟨0,by simp⟩
        · exact ha
      intro t
      obtain ⟨M,hM⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc f hr hl t
      refine ⟨M,?_⟩
      rintro _ ⟨u,hu,rfl⟩
      exact hM ⟨⟨u,hu⟩,rfl⟩
  have hNU (h : DriftsToNegInfinity P X) : ∀ᵐ w ∂P, U w := by
    filter_upwards [h,compact true] with w hw hc
    obtain ⟨T,hT⟩ := eventually_atTop.mp (tendsto_atBot.mp hw (0:ℝ))
    obtain ⟨M,hM⟩ := hc T
    refine ⟨max M 0,?_⟩
    rintro _ ⟨t,rfl⟩
    by_cases ht : t ≤ T
    · exact (show X t w ≤ M from hM ⟨t,⟨by positivity,ht⟩,rfl⟩).trans (le_max_left _ _)
    · exact (hT t (le_of_not_ge ht)).trans (le_max_right _ _)
  have hPD (h : DriftsToPosInfinity P X) : ∀ᵐ w ∂P, D w := by
    filter_upwards [h,compact false] with w hw hc
    obtain ⟨T,hT⟩ := eventually_atTop.mp (tendsto_atTop.mp hw (0:ℝ))
    obtain ⟨M,hM⟩ := hc T
    refine ⟨min (-M) 0,?_⟩
    rintro _ ⟨t,rfl⟩
    by_cases ht : t ≤ T
    · exact (min_le_left _ _).trans (neg_le.mpr (show -X t w ≤ M from hM ⟨t,⟨by positivity,ht⟩,rfl⟩))
    · exact (min_le_right _ _).trans (hT t (le_of_not_ge ht))
  have hND (h : DriftsToNegInfinity P X) : ∀ᵐ w ∂P, ¬ D w := by
    filter_upwards [h] with w hw
    rintro ⟨M,hM⟩
    obtain ⟨T,hT⟩ := eventually_atTop.mp (tendsto_atBot.mp hw (M-1))
    have hv := hM (mem_range_self T)
    have hq := hT T le_rfl
    linarith
  have hPU (h : DriftsToPosInfinity P X) : ∀ᵐ w ∂P, ¬ U w := by
    filter_upwards [h] with w hw
    rintro ⟨M,hM⟩
    obtain ⟨T,hT⟩ := eventually_atTop.mp (tendsto_atTop.mp hw (M+1))
    have hv := hM (mem_range_self T)
    have hq := hT T le_rfl
    linarith
  have hOU (h : OscillatesAtInfinity P X) : ∀ᵐ w ∂P, ¬ U w := by
    filter_upwards [h] with w hw
    rintro ⟨M,hM⟩
    obtain ⟨t,_,ht⟩ := hw.1 (M+1) 0
    have hv := hM (mem_range_self t)
    linarith
  have hOD (h : OscillatesAtInfinity P X) : ∀ᵐ w ∂P, ¬ D w := by
    filter_upwards [h] with w hw
    rintro ⟨M,hM⟩
    obtain ⟨t,_,ht⟩ := hw.2 (1-M) 0
    have hv := hM (mem_range_self t)
    linarith
  have notBoth (A : Omega → Prop) (hA : ∀ᵐ w ∂P, A w) (hnA : ∀ᵐ w ∂P, ¬ A w) : False := by
    obtain ⟨w,hw,hnw⟩ := (hA.and hnA).exists
    exact hnw hw
  refine ⟨?_,?_,?_⟩
  · intro hU
    rcases htri with h|h|h
    · exact h
    · exact (notBoth U hU (hPU h)).elim
    · exact (notBoth U hU (hOU h)).elim
  · intro hnU hpD
    have hnone (h : ∀ᵐ w ∂P, ¬ D w) : False :=
      hpD.ne' (measure_eq_zero_iff_ae_notMem.mpr h)
    rcases htri with h|h|h
    · exact (hnone (hND h)).elim
    · exact h
    · exact (hnone (hOD h)).elim
  · intro hnU hnD
    rcases htri with h|h|h
    · exact (notBoth U (hNU h) hnU).elim
    · exact (notBoth D (hPD h) hnD).elim
    · exact h
