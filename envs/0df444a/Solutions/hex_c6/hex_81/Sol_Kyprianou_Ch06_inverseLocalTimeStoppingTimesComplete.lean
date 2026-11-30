-- Prove2me | solution 1 for Kyprianou.Ch06.inverseLocalTimeStoppingTimesComplete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T12:19:22.469564+00:00
-- url     : https://prove2.me/submissions/9291f4f9-c3b2-447b-ab1c-73de534e2f7f

import Mathlib
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- The strict inverse is a stopping time for an almost surely increasing adapted clock in a complete filtration. -/
theorem rightInverseComplete
    {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hF : IsFiltration F) (hR : IsRightContinuousFiltration F)
    (hA : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t))
    (P : Measure Omega) (hM : ∀ᵐ w ∂P, Monotone (fun t => L t w))
    (hC : ∀ t (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A) (s : NNReal) :
    IsStopTime F (fun w => inverseLocalTime L s w) := by
  intro t
  rw [hR t, MeasurableSpace.measurableSet_iInf]
  intro u
  let Q := {q : ℚ // t < (q : ℝ).toNNReal ∧ (q : ℝ).toNNReal < u.1}
  let _ : MeasurableSpace Omega := F u.1
  let A := {w | inverseLocalTime L s w ≤ (t : WithTop NNReal)}
  let B := ⋂ q : Q, {w | s < L (q.1 : ℝ).toNNReal w}
  let N := {w | ¬ Monotone (fun t => L t w)}
  have hN : P N = 0 := ae_iff.mp hM
  have hEq (w : Omega) (hm : Monotone (fun t => L t w)) : w ∈ A ↔ w ∈ B := by
    change (inverseLocalTime L s w ≤ (t : WithTop NNReal)) ↔ _
    simp only [B, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hw q
      have hq : inverseLocalTime L s w < ((q.1 : ℝ).toNNReal : WithTop NNReal) :=
        lt_of_le_of_lt hw (WithTop.coe_lt_coe.mpr q.2.1)
      obtain ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := sInf_lt_iff.mp hq
      exact lt_of_lt_of_le hv (hm (WithTop.coe_lt_coe.mp hlt).le)
    · intro hw
      by_contra hn
      have ht : (t : WithTop NNReal) < inverseLocalTime L s w := lt_of_not_ge hn
      by_cases hh : inverseLocalTime L s w = ⊤
      · obtain ⟨q, _, hq, hqu⟩ := (NNReal.lt_iff_exists_rat_btwn t u.1).mp u.2
        have hle : inverseLocalTime L s w ≤ ((q : ℝ).toNNReal : WithTop NNReal) :=
          sInf_le ⟨(q : ℝ).toNNReal, hw ⟨q, hq, hqu⟩, rfl⟩
        exact (not_le_of_gt (WithTop.coe_lt_top _)) (hh ▸ hle)
      · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hh
        have htv : t < v := WithTop.coe_lt_coe.mp (hv ▸ ht)
        obtain ⟨q, _, hq, hqu⟩ :=
          (NNReal.lt_iff_exists_rat_btwn t (min v u.1)).mp (lt_min htv u.2)
        have hle : inverseLocalTime L s w ≤ ((q : ℝ).toNNReal : WithTop NNReal) :=
          sInf_le ⟨(q : ℝ).toNNReal, hw ⟨q, hq, (lt_min_iff.mp hqu).2⟩, rfl⟩
        exact (not_le_of_gt (WithTop.coe_lt_coe.mpr (lt_min_iff.mp hqu).1))
          (hv ▸ hle)
  have hB : @MeasurableSet Omega (F u.1) B := by
    refine MeasurableSet.iInter (fun q => ?_)
    exact hF.1 q.2.2.le _ (measurableSet_lt measurable_const (hA (q.1 : ℝ).toNNReal))
  have hAN : P (A ∩ N) = 0 := measure_mono_null Set.inter_subset_right hN
  have hDecomp : A = (B \ N) ∪ (A ∩ N) := by
    ext w
    by_cases hw : w ∈ N
    · simp [hw]
    · simp [hw, hEq w (not_not.mp hw)]
  change @MeasurableSet Omega (F u.1) A; rw [hDecomp]
  exact (hB.diff (hC u.1 N hN)).union (hC u.1 (A ∩ N) hAN)

/-- Left inverse stopping times follow from the right inverse family without
any sample-path regularity assumption. -/
theorem leftInverseFromRight
    {Omega : Type}
    (F : NNReal → MeasurableSpace Omega) (L : NNReal → Omega → NNReal)
    (h : ∀ u, IsStopTime F (fun w => inverseLocalTime L u w)) (s : NNReal) :
    IsStopTime F (fun w => inverseLocalTimeLeft L s w) := by
  intro t
  let _ : MeasurableSpace Omega := F t
  by_cases hs : s = 0
  · simp [inverseLocalTimeLeft, hs]
  let Q := {q : ℚ // (q : ℝ).toNNReal < s}
  have hmono (w : Omega) : Monotone (fun u => inverseLocalTime L u w) := by
    intro a b hab; apply sInf_le_sInf
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, lt_of_le_of_lt hab hv, rfl⟩
  have hEq : {w | inverseLocalTimeLeft L s w ≤ (t : WithTop NNReal)} =
      ⋂ q : Q, {w | inverseLocalTime L (q.1 : ℝ).toNNReal w ≤ (t : WithTop NNReal)} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, inverseLocalTimeLeft, if_neg hs]
    constructor
    · intro hw q
      have hm : inverseLocalTime L (q.1 : ℝ).toNNReal w ∈
          (fun u : NNReal => inverseLocalTime L u w) '' {u : NNReal | u < s} :=
        ⟨(q.1 : ℝ).toNNReal, q.2, rfl⟩
      exact le_trans (le_sSup hm) hw
    · intro hw; apply sSup_le
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨q, _, hvq, hqs⟩ := (NNReal.lt_iff_exists_rat_btwn v s).mp hv
      exact le_trans (hmono w hvq.le) (hw ⟨q, hqs⟩)
  rw [hEq]; exact MeasurableSet.iInter (fun q => h (q.1 : ℝ).toNNReal t)

/-- Lemma 6.9 with completeness of the filtration made explicit. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hC : ∀ t (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A) :
    ∀ s : NNReal,
      IsStopTime F (fun w => inverseLocalTime L s w) ∧
      IsStopTime F (fun w => inverseLocalTimeLeft L s w) := by
  have hM := hL.2.2.2.1.mono (fun _ hw => hw.2.1)
  have hR := rightInverseComplete F L hL.1 hL.2.1 hL.2.2.1 P hM hC
  exact fun s => ⟨hR s, leftInverseFromRight F L hR s⟩
