-- Prove2me | solution 1 for RefractedLevy2010.Bridges.weakContinuousPathModulus
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:47:41.17669+00:00
-- url     : https://prove2.me/submissions/b8f2444f-99ed-4d7c-bddf-6259f094f8db

import Mathlib
import Theorems.hex_83.hex_65.Thm_RefractedLevy2010_Bridges_compactPathModulusContinuity
import Theorems.hex_0a.hex_03.Thm_RefractedLevy2010_Bridges_weakClosedEventBound

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem solution {I : Type*} [MetricSpace I] [CompactSpace I] [MeasurableSpace C(I,ℝ)] [BorelSpace C(I,ℝ)]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → C(I,ℝ)) (Y : Ω' → C(I,ℝ))
    (hLaw : TendstoInDistribution X atTop Y (fun _ => P) Q)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop,
      P {ω | ∃ s t : I, dist s t ≤ δ ∧ ε ≤ dist (X n ω s) (X n ω t)} ≤ ENNReal.ofReal η := by
  classical
  let M (d : ℝ) (f : C(I,ℝ)) :=
    sSup ({0} ∪ {v : ℝ | ∃ s t : I, dist s t ≤ d ∧ v = dist (f s) (f t)})
  let E (d : ℝ) (f : C(I,ℝ)) : Set ℝ :=
    {0} ∪ {v : ℝ | ∃ s t : I, dist s t ≤ d ∧ v = dist (f s) (f t)}
  have hE (d : ℝ) (f : C(I,ℝ)) : (E d f).Nonempty := ⟨0,Or.inl rfl⟩
  have hB (d : ℝ) (f : C(I,ℝ)) : BddAbove (E d f) := by
    refine ⟨‖f‖+‖f‖,?_⟩
    intro v hv
    rcases hv with h|⟨s,t,hst,rfl⟩
    · have hv0 : v = 0 := h
      rw [hv0]
      positivity
    · exact (dist_triangle (f s) 0 (f t)).trans
        (add_le_add (by simpa using f.norm_coe_le_norm s)
          (by simpa [dist_comm] using f.norm_coe_le_norm t))
  have hMono (f : C(I,ℝ)) : Monotone (fun d => M d f) := by
    intro a b hab
    apply csSup_le (hE a f)
    intro v hv
    apply le_csSup (hB b f)
    rcases hv with H|⟨s,t,H,rfl⟩
    · exact Or.inl H
    · exact Or.inr ⟨s,t,H.trans hab,rfl⟩
  let d (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hdA : Antitone d := by
    intro i j h
    have h' : (i:ℝ) ≤ j := by exact_mod_cast h
    exact one_div_le_one_div_of_le (by positivity : 0 < (i:ℝ)+1) (add_le_add_left h' _)
  have hd0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let B (n : ℕ) : Set (C(I,ℝ)) := {f | ε ≤ M (d n) f}
  have hBC (n : ℕ) : IsClosed (B n) :=
    isClosed_le continuous_const (RefractedLevy2010.Bridges.compactPathModulusContinuity (I := I) (d n)).1.continuous
  let A (n : ℕ) := Y ⁻¹' B n
  have hAM (n : ℕ) : NullMeasurableSet (A n) Q :=
    hLaw.aemeasurable_limit.nullMeasurableSet_preimage (hBC n).measurableSet
  have hAA : Antitone A := by
    intro i j h ω hw
    exact (show ε ≤ M (d j) (Y ω) from hw).trans (hMono _ (hdA h))
  have hEmpty : (⋂ n,A n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω H
    obtain ⟨r,hr,hNear⟩ :=
      (RefractedLevy2010.Bridges.compactPathModulusContinuity (I := I) 0).2.2 (Y ω) (ε/2) (by positivity)
    obtain ⟨n,hn⟩ := ((tendsto_order.mp hd0).2 r hr).exists
    have hbound : M (d n) (Y ω) ≤ ε/2 := by
      apply csSup_le (hE _ _)
      intro v hv
      rcases hv with h|⟨s,t,hst,rfl⟩
      · have he : v = 0 := h
        rw [he]
        positivity
      · exact hNear s t (hst.trans hn.le)
    have HH : ε ≤ M (d n) (Y ω) := mem_iInter.mp H n
    linarith
  have hP := tendsto_measure_iInter_atTop hAM hAA ⟨0,measure_ne_top Q _⟩
  rw [hEmpty,measure_empty] at hP
  obtain ⟨n,hn⟩ := ((tendsto_order.mp hP).2 _ (ENNReal.ofReal_pos.mpr hη)).exists
  have hBound := RefractedLevy2010.Bridges.weakClosedEventBound P Q X Y hLaw
    (B n) (hBC n) (ENNReal.ofReal η) hn
  refine ⟨d n,hd n,hBound.mono (fun k hk => ?_)⟩
  refine (measure_mono (t := X k ⁻¹' B n) ?_).trans hk
  rintro ω ⟨s,t,hs,he⟩
  exact he.trans (le_csSup (hB _ _) (Or.inr ⟨s,t,hs,rfl⟩))
