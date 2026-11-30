-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.antitoneLevyZeroOrBoundedContacts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T16:55:26.145482+00:00
-- url     : https://prove2.me/submissions/8df17fc8-52d9-4d46-b6dc-eb4150e3132c

import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- A nonincreasing Lévy process either vanishes or eventually leaves
its initial running maximum forever. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependent : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {w | w ∈ B ∧ ∀ i, X (s+times i) w-X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hAnti : ∀ᵐ w ∂P, Antitone (fun t => X t w)) :
    (∀ᵐ w ∂P, ∀ t, X t w = 0) ∨
      (∀ᵐ w ∂P, ∃ b : NNReal, MaximumContactTimes X w ⊆ Iic b) := by
  classical
  by_cases hex : ∃ u : NNReal, 0 < P {w | X u w < 0}
  · right
    obtain ⟨u,hu⟩ := hex
    let q := P {w | X u w = 0}
    have hq : q < 1 := by
      have hm : MeasurableSet {w | X u w = 0} :=
        measurableSet_eq_fun (hX.1 u) measurable_const
      have hpos : 0 < P ({w | X u w = 0}ᶜ) :=
        hu.trans_le (measure_mono (fun w hw => by
          change X u w ≠ 0
          exact ne_of_lt hw))
      rw [measure_compl hm (measure_ne_top P _),measure_univ] at hpos
      exact lt_of_not_ge (fun h => (not_lt_of_ge (tsub_eq_zero_of_le h).le) hpos)
    let E (n : Nat) : Set Omega := {w | X ((n : NNReal)*u) w = 0}
    have hpow (n : Nat) : P (E n) = q^n := by
      induction n with
      | zero =>
        have he : E 0 =ᵐ[P] (univ : Set Omega) := by
          filter_upwards [hX.2.1] with w hw
          apply propext
          change w ∈ E 0 ↔ w ∈ (univ : Set Omega)
          simp [E,hw]
        rw [measure_congr he,measure_univ,pow_zero]
      | succ n ih =>
        let s : NNReal := (n : NNReal)*u
        have h := hIndependent s 1 (fun _ => u) (fun _ => {0}) (E n)
          (fun _ => measurableSet_singleton 0)
          (measurableSet_eq_fun (hAdapted s) measurable_const)
        simp only [Fin.forall_fin_one,mem_singleton_iff] at h
        have he : E (n+1) =ᵐ[P]
            {w | w ∈ E n ∧ X (s+u) w-X s w = 0} := by
          filter_upwards [hAnti,hX.2.1] with w hw hz
          have ht : (((n+1 : Nat) : NNReal)*u) = s+u := by
            dsimp [s]; push_cast; ring
          change (X (((n+1 : Nat) : NNReal)*u) w = 0) =
            (X s w = 0 ∧ X (s+u) w-X s w = 0)
          rw [ht]
          apply propext
          have h0 : X s w ≤ 0 := (hw zero_le).trans_eq hz
          have h1 : X (s+u) w ≤ X s w := hw (by simp)
          constructor
          · intro he
            exact ⟨by linarith,by linarith⟩
          · rintro ⟨h₀,h₁⟩
            linarith
        rw [measure_congr he,h,ih,pow_succ]
    have hnull : P (⋂ n, E n) = 0 := by
      apply le_antisymm _ bot_le
      apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
      apply Eventually.of_forall
      intro n
      rw [← hpow]
      exact measure_mono (iInter_subset E n)
    have hsome : ∀ᵐ w ∂P, ∃ n : Nat, X ((n : NNReal)*u) w ≠ 0 := by
      rw [ae_iff]
      have he : {w | ¬ ∃ n : Nat, X ((n : NNReal)*u) w ≠ 0} = ⋂ n, E n := by
        ext w
        simp [E]
      rw [he]
      exact hnull
    filter_upwards [hsome,hAnti,hX.2.1] with w hw ha hz
    obtain ⟨n,hn⟩ := hw
    let b : NNReal := (n : NNReal)*u
    have hb : X b w < 0 := lt_of_le_of_ne ((ha zero_le).trans_eq hz) hn
    refine ⟨b,fun t ht => ?_⟩
    change t ≤ b
    by_contra! hbt
    have hm : runningMaximum X t w = 0 := by
      unfold runningMaximum
      apply le_antisymm
      · apply csSup_le (show ((fun v : NNReal => X v w) '' Icc 0 t).Nonempty from
          ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩)
        rintro x ⟨v,_,rfl⟩
        exact (ha zero_le).trans_eq hz
      · have hbb : BddAbove ((fun v => X v w) '' Icc 0 t) :=
          ⟨0,fun x hx => by
            obtain ⟨v,_,hv⟩ := hx
            rw [← hv]
            exact (ha zero_le).trans_eq hz⟩
        have h := le_csSup hbb (show X 0 w ∈ (fun v => X v w) '' Icc 0 t from
          ⟨0,⟨le_rfl,zero_le⟩,rfl⟩)
        simpa only [hz] using h
    change X t w = runningMaximum X t w at ht
    rw [hm] at ht
    have hlt := (ha hbt.le).trans_lt hb
    linarith
  · left
    have hq (q : ℚ≥0) : ∀ᵐ w ∂P, ¬ X (q : NNReal) w < 0 := by
      rw [ae_iff]
      simpa using (le_antisymm (le_of_not_gt (fun h => hex ⟨q,h⟩)) bot_le :
        P {w | X (q : NNReal) w < 0} = 0)
    filter_upwards [ae_all_iff.mpr hq,hAnti,hX.2.1] with w hw ha hz
    intro t
    apply le_antisymm ((ha zero_le).trans_eq hz)
    by_contra! h
    obtain ⟨q,ht,_,_⟩ :=
      AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
        (fun _ : NNReal => (1 : Real)) t (t+1) (by simp) zero_lt_one continuousWithinAt_const
    exact hw q ((ha ht.le).trans_lt h)
