-- Prove2me | solution 1 for canonicalExcursionTailMarginalMarkedCase
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T08:38:54.49138+00:00
-- url     : https://prove2.me/submissions/20f69bfe-ae07-4a83-ad77-3c52624f3e07

import Theorems.hex_88.hex_6e.Thm_Kyprianou_Ch06_WorkerC_markedInverseContactAndResidual
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_46.hex_be.Thm_canonicalExcursionTraceTestMeasurableV7
import Theorems.hex_c3.hex_b8.Thm_excursionStateTranslationAtMarkedCrossingV8
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_68.hex_c1.Thm_Kyprianou_Ch06_canonicalIndexedExcursionDataValidV2
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_a5.hex_6f.Thm_markedClockRestartTripleLawWithOvershootV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hIrregular : IsIrregularFor P X 0 (Set.Ici (0 : Real))) :
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let config := preterminalExcursionConfigurationV2 X L
    let actual : Omega → WithTop NNReal × Option ExcursionMarkV2 ×
        Measure (NNReal × ExcursionMarkV2) :=
      fun w => (life w, term w, config w)
    let tail (s : NNReal) (w : Omega) :
        WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
      (if life w = ⊤ then ⊤ else
        (((life w).untopD 0 - s : NNReal) : WithTop NNReal),
        term w,
        ((config w).restrict
          {a : NNReal × ExcursionMarkV2 | s < a.1}).map
          (fun a => (a.1 - s, a.2)))
    ∀ (s : NNReal)
      (B : Set (WithTop NNReal × Option ExcursionMarkV2 ×
        Measure (NNReal × ExcursionMarkV2))),
      MeasurableSet B →
      P {w | (s : WithTop NNReal) < life w ∧ tail s w ∈ B} =
        P {w | (s : WithTop NNReal) < life w} *
          P {w | actual w ∈ B} := by
  have markedExcursionInverseSuppliesCrossingConditionsV8 {Ω : Type}
      (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
      (C : Set NNReal) (hC : ∀ t ∈ C, X t w = runningMaximum X t w)
      (hFin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
      (M : Nat → NNReal)
      (hL : ∀ t, L t w = ∑ i ∈ Finset.range ((C ∩ Ioc 0 t).ncard+1), M i)
      (s T : NNReal) (n : Nat)
      (hlo : (∑ i ∈ Finset.range n, M i) ≤ s)
      (hhi : s < ∑ i ∈ Finset.range (n+1), M i)
      (hT : excursionInverseClockV2 L s w = (T : WithTop NNReal)) :
      (∀ t : NNReal, t < T → L t w ≤ s) ∧
      s < L T w ∧ X T w = runningMaximum X T w := by
    obtain ⟨hContact,hCount,_⟩ := Kyprianou.Ch06.WorkerC.markedInverseContactAndResidual
      L w C hFin M hL s T n hlo hhi hT
    refine ⟨?_,?_,?_⟩
    · intro t ht
      by_contra! hh
      have he : excursionInverseClockV2 L s w ≤ (t : WithTop NNReal) :=
        sInf_le ⟨t,hh,rfl⟩
      exact ht.not_ge (WithTop.coe_le_coe.mp (hT ▸ he))
    · rw [hL,hCount]
      exact hhi
    · rcases hContact with ⟨_,rfl⟩ | ⟨_,_,hTc⟩
      · have he : ((fun t : NNReal => X t w) '' Icc 0 0) = {X 0 w} := by simp
        rw [runningMaximum,he,csSup_singleton]
      · exact hC T hTc
  
  have markedExcursionInverseCrossesAtContactV8
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
      (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
      ∀ s : NNReal, ∀ᵐ w ∂P, (s : WithTop NNReal) < totalLocalTimeV2 L w →
        let T := (excursionInverseClockV2 L s w).untopD 0
        (∀ t : NNReal, t < T → L t w ≤ s) ∧ s < L T w ∧ X T w = runningMaximum X T w := by
    classical
    obtain ⟨rate,hr,M,hM,hTail,hPrefix,hRect,hCount⟩ := hMarked
    intro s
    filter_upwards [hCount] with w hw
    intro hlive
    let C : Set NNReal := {t | X t w = runningMaximum X t w}
    have hC (t : NNReal) :
        {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w} = C ∩ Ioc 0 t := by
      ext u
      simp [C,and_assoc,and_left_comm,and_comm]
    have hFin (t : NNReal) : (C ∩ Ioc 0 t).Finite := hC t ▸ (hw t).1
    have hL (t : NNReal) : L t w = ∑ i ∈ Finset.range ((C ∩ Ioc 0 t).ncard+1), M i w := by
      obtain ⟨hf,he⟩ := hw t
      rw [he,← hC t,Set.ncard_eq_toFinset_card _ hf]
    obtain ⟨t,ht⟩ := lt_iSup_iff.mp hlive
    have ht' := WithTop.coe_lt_coe.mp ht
    have hex : ∃ n, s < ∑ i ∈ Finset.range (n+1), M i w := by
      exact ⟨(C ∩ Ioc 0 t).ncard,hL t ▸ ht'⟩
    let n := Nat.find hex
    have hhi : s < ∑ i ∈ Finset.range (n+1), M i w := Nat.find_spec hex
    have hlo : (∑ i ∈ Finset.range n, M i w) ≤ s := by
      cases hn : n with
      | zero => simp
      | succ k =>
        change Nat.find hex = k+1 at hn
        have hlt : k < Nat.find hex := by rw [hn]; exact Nat.lt_succ_self k
        exact le_of_not_gt (Nat.find_min hex hlt)
    have hfin : excursionInverseClockV2 L s w ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (sInf_le ⟨t,ht',rfl⟩)
    obtain ⟨T,hT⟩ := WithTop.ne_top_iff_exists.mp hfin
    rw [← hT,WithTop.untopD_coe]
    exact markedExcursionInverseSuppliesCrossingConditionsV8 X L w C (fun _ h => h)
      hFin (fun n => M n w) hL s T n hlo hhi hT.symm
  dsimp only
  intro s B hB
  obtain ⟨C, hC, hTrace⟩ := canonicalExcursionTraceTestMeasurableV7 B hB
  let T (w : Omega) := (excursionInverseClockV2 L s w).untopD 0
  let o (w : Omega) (t : NNReal) : ℝ × ℝ × NNReal := (X t w, 0, L t w)
  let g (w : Omega) (t : NNReal) : ℝ × ℝ × NNReal :=
    (X (T w+t) w - X (T w) w, 0, L (T w+t) w-s)
  have hCad (w : Omega) (hx : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t ∧
      (t = 0 ∨ ∃ a, Tendsto (fun u => X u w) (nhdsWithin t (Iio t)) (nhds a)))
      (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun r => X r w) (fun r => (hx r).1) (fun r => by
        rcases (hx r).2 with h | h
        · subst r
          exact ⟨X 0 w,by simp⟩
        · exact h) t
    exact ⟨b,fun y ⟨r,hr,hey⟩ => hey ▸ hb ⟨⟨r,hr⟩,rfl⟩⟩
  have hV := Kyprianou.Ch06.canonicalIndexedExcursionDataValidV2 P X F L hX hLocal hComplete
    hAdapted hIndependentOfPast
  have hOriginal : ∀ᵐ w ∂P, o w ∈ C ↔
      (totalLocalTimeV2 L w, terminalExcursionV2 X L w,
        preterminalExcursionConfigurationV2 X L w) ∈ B := by
    filter_upwards [hX.2.1, hX.2.2.2.2, hLocal.2.2.2.1,hV] with w h0 hx hd hv
    have h := hTrace (o w) (by
      refine ⟨h0,fun t => (hx t).1,hCad w hx,hd.2.1,?_⟩
      intro s' z hz
      exact hv s' z hz)
    exact h.symm
  have hShift : ∀ᵐ w ∂P, (s : WithTop NNReal) < totalLocalTimeV2 L w →
      (g w ∈ C ↔
      ((if totalLocalTimeV2 L w = ⊤ then ⊤ else
          (((totalLocalTimeV2 L w).untopD 0 - s : NNReal) : WithTop NNReal)),
          terminalExcursionV2 X L w,
          ((preterminalExcursionConfigurationV2 X L w).restrict
            {a : NNReal × ExcursionMarkV2 | s < a.1}).map
            (fun a => (a.1 - s, a.2))) ∈ B) := by
    filter_upwards [hX.2.2.2.2, hLocal.2.2.2.1,hV,
      markedExcursionInverseCrossesAtContactV8 P X L (hLocal.2.2.2.2.2.2.2 hIrregular) s]
      with w hx hd hv ht hLive
    obtain ⟨hpre,hcross,hcontact⟩ := ht hLive
    obtain ⟨hValid,hEq⟩ := excursionStateTranslationAtMarkedCrossingV8 X L w (T w) s
      hd.2.1 hpre hcross (hCad w hx) hcontact hv
    have h := hTrace (g w) (by
      refine ⟨?_,?_,?_,?_,?_⟩
      · simp [g]
      · intro t
        change ContinuousWithinAt (fun u => X (T w + u) w - X (T w) w) (Ici t) t
        apply ContinuousWithinAt.sub _ continuousWithinAt_const
        exact ((hx (T w+t)).1).comp (continuousWithinAt_const.add continuousWithinAt_id)
          (fun u hu => add_le_add_right hu (T w))
      · intro t
        obtain ⟨b,hb⟩ := hCad w hx (T w+t)
        refine ⟨b-X (T w) w,?_⟩
        rintro _ ⟨u,hu,rfl⟩
        change X (T w+u) w - X (T w) w ≤ b - X (T w) w
        exact sub_le_sub_right (hb ⟨T w+u,⟨zero_le,add_le_add_right hu.2 (T w)⟩,rfl⟩) _
      · intro u v huv
        change L (T w+u) w-s ≤ L (T w+v) w-s
        exact tsub_le_tsub_right (hd.2.1 (add_le_add_right huv (T w))) _
      · intro r z hz
        exact hValid r z hz)
    change ((totalLocalTimeV2 (fun t v => L (T w+t) v-s) w,
      terminalExcursionV2 (fun t v => X (T w+t) v - X (T w) v) (fun t v => L (T w+t) v-s) w,
      preterminalExcursionConfigurationV2 (fun t v => X (T w+t) v - X (T w) v)
        (fun t v => L (T w+t) v-s) w) ∈ B ↔ g w ∈ C) at h
    rw [hEq] at h
    exact h.symm
  have h := markedClockRestartTripleLawWithOvershootV8 P X F L hX hLocal hComplete hAdapted
    hIndependentOfPast hIrregular s C hC
  have hL : P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w ∧ g w ∈ C} =
      P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w ∧
        ((if totalLocalTimeV2 L w = ⊤ then ⊤ else
          (((totalLocalTimeV2 L w).untopD 0 - s : NNReal) : WithTop NNReal)),
          terminalExcursionV2 X L w,
          ((preterminalExcursionConfigurationV2 X L w).restrict
            {a : NNReal × ExcursionMarkV2 | s < a.1}).map
            (fun a => (a.1 - s, a.2))) ∈ B} := by
    apply measure_congr
    filter_upwards [hShift] with w hw
    exact propext ⟨fun h => ⟨h.1,(hw h.1).mp h.2⟩,fun h => ⟨h.1,(hw h.1).mpr h.2⟩⟩
  have hR : P {w | o w ∈ C} =
      P {w | (totalLocalTimeV2 L w, terminalExcursionV2 X L w,
        preterminalExcursionConfigurationV2 X L w) ∈ B} := by
    apply measure_congr
    filter_upwards [hOriginal] with w hw
    exact propext hw
  change P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w ∧ g w ∈ C} =
      P {w | (s : WithTop NNReal) < totalLocalTimeV2 L w} * P {w | o w ∈ C} at h
  rw [hL,hR] at h
  exact h

