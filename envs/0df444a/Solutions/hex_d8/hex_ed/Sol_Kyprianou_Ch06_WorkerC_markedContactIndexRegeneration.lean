-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.markedContactIndexRegeneration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:17:14.835235+00:00
-- url     : https://prove2.me/submissions/4f3ece85-0532-4315-813c-06b7a5a6fa3b

import Theorems.hex_03.hex_50.Thm_Kyprianou_Ch06_WorkerC_markedContactRestartEvaluation
import Theorems.hex_35.hex_76.Thm_Kyprianou_Ch06_WorkerC_markedContactCountAdapted
import Theorems.hex_89.hex_cb.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactIndexStop
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- The chronological indexed contacts form a killed regenerative sequence;
the random exponential clock is not yet used to randomise the index. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let C : Omega → Set NNReal := fun w => {r | X r w = runningMaximum X r w}
    let T : Nat → Omega → WithTop NNReal := fun n w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
    let Y : Nat → Omega → NNReal × NNReal := fun n w =>
      ((T n w).untopD 0,(X ((T n w).untopD 0) w).toNNReal)
    (∀ n, IsStopTime F (T n)) ∧
    (∀ n k : Nat, 0 < k → ∀ D : Set Omega,
      @MeasurableSet Omega (InformationAtStop F (T n)) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
      P {w | T (n+k) w ≠ ⊤ ∧ w ∈ D ∧ Y (n+k) w - Y n w ∈ B} =
        P {w | T n w ≠ ⊤ ∧ w ∈ D} * P {w | T k w ≠ ⊤ ∧ Y k w ∈ B}) := by
  classical
  dsimp only
  let C : Omega → Set NNReal := fun w => {r | X r w = runningMaximum X r w}
  let T : Nat → Omega → WithTop NNReal := fun n w =>
    sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
  let R (n : Nat) (w : Omega) := (T n w).untopD 0
  let Y (n : Nat) (w : Omega) : NNReal × NNReal := (R n w,(X (R n w) w).toNNReal)
  obtain ⟨rate,hrate,M,hM,hTail,hPrefix,hRect,hCount⟩ := hMarked
  have hpos : ∀ᵐ w ∂P, ∀ i, 0 < M i w := by
    apply ae_all_iff.mpr
    intro i
    apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const (hM i))).2
    simpa using hTail i 0
  have hclock : ∀ᵐ w ∂P, ∀ t, (C w ∩ Ioc 0 t).Finite ∧
      L t w = ∑ i ∈ Finset.range ((C w ∩ Ioc 0 t).ncard+1), M i w := by
    filter_upwards [hCount] with w hw
    intro t
    obtain ⟨hf,he⟩ := hw t
    have hs : {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w} =
        C w ∩ Ioc 0 t := by ext u; simp [C,and_assoc,and_left_comm,and_comm]
    refine ⟨hs ▸ hf,?_⟩
    rw [he,← hs,Set.ncard_eq_toFinset_card _ hf]
  have hCountAdapt := Kyprianou.Ch06.WorkerC.markedContactCountAdapted P F hL.1 hComplete C M L
    hL.2.2.1 (by filter_upwards [hpos,hclock] with w hp hc; exact ⟨hp,hc⟩)
  have hT0 (w : Omega) : T 0 w = 0 := by
    apply le_antisymm _ bot_le
    exact sInf_le ⟨0,Nat.zero_le _,rfl⟩
  have hStop (n : Nat) : IsStopTime F (T n) := by
    by_cases hn : n = 0
    · subst n
      intro t
      simp only [hT0,zero_le,Set.setOf_true]
      exact MeasurableSet.univ
    · exact (Kyprianou.Ch06.WorkerC.locallyFiniteContactIndexStop P F hComplete C hCountAdapt
        (by filter_upwards [hclock] with w hw; exact fun t => (hw t).1) n (Nat.pos_of_ne_zero hn)).1
  have hMono (w : Omega) : Monotone (fun n => T n w) := by
    intro a b hab
    apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    exact sInf_le ⟨t,hab.trans ht,rfl⟩
  have hcoe (n : Nat) (w : Omega) (hn : T n w ≠ ⊤) :
      T n w = (R n w : WithTop NNReal) := by
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hn
    change T n w = (↑((T n w).untopD 0) : WithTop NNReal)
    rw [← hu,WithTop.untopD_coe]
  have hContact : ∀ᵐ w ∂P, ∀ n, T n w ≠ ⊤ →
      X (R n w) w = runningMaximum X (R n w) w ∧ (C w ∩ Ioc 0 (R n w)).ncard = n := by
    filter_upwards [hclock] with w hw
    intro n hn
    by_cases hz : n = 0
    · subst n
      have he : R 0 w = 0 := by simp [R,hT0]
      rw [he]
      simp [runningMaximum]
    · obtain ⟨_,hmem,hcard,_⟩ := Kyprianou.Ch06.WorkerC.finiteContactThresholdAttained
        (C w) (fun t => (hw t).1) n (Nat.pos_of_ne_zero hz) (R n w) (hcoe n w hn)
      exact ⟨hmem,hcard⟩
  refine ⟨hStop,?_⟩
  intro n k hk D hD B hB
  obtain ⟨G,hG,hEval⟩ := Kyprianou.Ch06.WorkerC.markedContactRestartEvaluation k hk
  let H (z : NNReal → Real × Real × NNReal) : NNReal × NNReal :=
    ((G z).1.untopD 0,(G z).2.toNNReal)
  have hH : Measurable H := ((WithTop.measurable_untopD 0).comp hG.fst).prodMk
    (measurable_real_toNNReal.comp hG.snd)
  let E : Set (NNReal → Real × Real × NNReal) :=
    ((fun z => (G z).1) ⁻¹' ({⊤} : Set (WithTop NNReal)))ᶜ ∩ H ⁻¹' B
  have hE : MeasurableSet E := (hG.fst (measurableSet_singleton ⊤)).compl.inter (hH hB)
  have hBad : P {w | T n w ≠ ⊤ ∧ X (R n w) w ≠ runningMaximum X (R n w) w} = 0 := by
    rw [← measure_empty (μ := P)]
    apply measure_congr
    filter_upwards [hContact] with w hw
    exact propext (iff_false_intro (fun h => h.2 (hw n h.1).1))
  have hOrig : {w | OriginalLocalTimeTriple X L w ∈ E} =ᵐ[P]
      {w | T k w ≠ ⊤ ∧ Y k w ∈ B} := by
    filter_upwards [hclock,hpos,hX.2.2.2.2,hX.2.1] with w hc hp hx hz
    let z := OriginalLocalTimeTriple X L w
    have he := hEval (fun t => X t w) (fun t => L t w) (C w) (fun i => M i w)
      (fun t => (hc t).1) hp (fun t => (hc t).2) (fun t => (hx t).1)
      0 0 (hT0 w) (by simp) z
      (by intro r; simp [z,OriginalLocalTimeTriple,hz])
      (by intro r; simp [z,OriginalLocalTimeTriple])
    have h1 : T k w = (G z).1 := by simpa [T] using he.1
    have h2 (hf : T k w ≠ ⊤) : H z = Y k w := by
      have he2 := he.2 (R k w) (by simpa [T] using hcoe k w hf)
      change ((G z).1.untopD 0,(G z).2.toNNReal) = _
      rw [← h1,he2,hz,sub_zero]
    apply propext
    change ((G z).1 ≠ ⊤ ∧ H z ∈ B) ↔ _
    rw [← h1]
    exact and_congr_right (fun hf => by rw [h2 hf])
  have hShift : {w | T n w ≠ ⊤ ∧ w ∈ D ∧ ShiftedLocalTimeTriple X L (T n) w ∈ E} =ᵐ[P]
      {w | T (n+k) w ≠ ⊤ ∧ w ∈ D ∧ Y (n+k) w - Y n w ∈ B} := by
    filter_upwards [hclock,hpos,hContact,hX.2.2.2.2,hX.2.1] with w hc hp hct hx hz
    apply propext
    by_cases hn : T n w = ⊤
    · have ht : T (n+k) w = ⊤ := top_unique (hn ▸ hMono w (Nat.le_add_right n k))
      change (T n w ≠ ⊤ ∧ w ∈ D ∧ ShiftedLocalTimeTriple X L (T n) w ∈ E) ↔
        (T (n+k) w ≠ ⊤ ∧ w ∈ D ∧ Y (n+k) w - Y n w ∈ B)
      simp [hn,ht]
    · let u := R n w
      let z := ShiftedLocalTimeTriple X L (T n) w
      have he := hEval (fun t => X t w) (fun t => L t w) (C w) (fun i => M i w)
        (fun t => (hc t).1) hp (fun t => (hc t).2) (fun t => (hx t).1)
        n u (hcoe n w hn) (hct n hn).2 z
        (by intro r; simp [z,ShiftedLocalTimeTriple,hn,u,R])
        (by intro r; simp [z,ShiftedLocalTimeTriple,hn,u,R])
      have h1 : T (n+k) w = (u : WithTop NNReal) + (G z).1 := he.1
      have hsurv : (G z).1 ≠ ⊤ ↔ T (n+k) w ≠ ⊤ := by
        rw [h1]
        by_cases htop : (G z).1 = ⊤
        · rw [htop,WithTop.add_top]
        · obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp htop
          rw [← ha]
          exact iff_of_true WithTop.coe_ne_top (by
            rw [← WithTop.coe_add]
            exact WithTop.coe_ne_top)
      have h2 (hf : T (n+k) w ≠ ⊤) : H z = Y (n+k) w - Y n w := by
        let v := R (n+k) w
        have huv : u ≤ v := WithTop.coe_le_coe.mp (by rw [← hcoe n w hn,← hcoe (n+k) w hf]; exact hMono w (Nat.le_add_right n k))
        have hg : (G z).1 = ((v-u : NNReal) : WithTop NNReal) := by
          obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (hsurv.mpr hf)
          have h := (hcoe (n+k) w hf).symm.trans h1
          rw [← hr,← WithTop.coe_add] at h
          have heq := WithTop.coe_injective h
          change v = u+r at heq
          rw [heq,add_tsub_cancel_left]
          exact hr.symm
        have hv := he.2 v (hcoe (n+k) w hf)
        have hb (r : NNReal) : BddAbove ((fun t => X t w) '' Icc 0 r) := by
          have h := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
            (fun t => X t w) (fun t => (hx t).1) (fun t => by
              rcases (hx t).2 with h | h
              · subst t; exact ⟨X 0 w,by simp⟩
              · exact h) r
          obtain ⟨b,hb⟩ := h
          exact ⟨b,fun y ⟨t,ht,hy⟩ => hy ▸ hb ⟨⟨t,ht⟩,rfl⟩⟩
        have hu0 : 0 ≤ X u w := by
          rw [(hct n hn).1,← hz]
          exact le_csSup (hb u) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
        have hheight : X u w ≤ X v w := by
          rw [(hct (n+k) hf).1]
          exact le_csSup (hb v) ⟨u,⟨zero_le,huv⟩,rfl⟩
        change ((G z).1.untopD 0,(G z).2.toNNReal) =
          (v-u,(X v w).toNNReal-(X u w).toNNReal)
        rw [hg,WithTop.untopD_coe,hv]
        congr 1
        apply NNReal.eq
        rw [Real.coe_toNNReal _ (sub_nonneg.mpr hheight),
          NNReal.coe_sub (Real.toNNReal_mono hheight),
          Real.coe_toNNReal _ (hu0.trans hheight),Real.coe_toNNReal _ hu0]
      change (T n w ≠ ⊤ ∧ w ∈ D ∧ (G z).1 ≠ ⊤ ∧ H z ∈ B) ↔ _
      rw [hsurv]
      constructor
      · rintro ⟨_,hd,hf,hb⟩
        exact ⟨hf,hd,by simpa [h2 hf] using hb⟩
      · rintro ⟨hf,hd,hb⟩
        exact ⟨hn,hd,hf,by simpa [h2 hf] using hb⟩
  have hreg := hL.2.2.2.2.2.1 (T n) (hStop n) hBad D hD E hE
  rw [measure_congr hShift,measure_congr hOrig] at hreg
  exact hreg
