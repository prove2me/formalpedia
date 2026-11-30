-- Prove2me | solution 1 for Kyprianou.Ch06.stableRunningMaximumContinuousClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:28:04.607134+00:00
-- url     : https://prove2.me/submissions/08ac7a81-b3d2-438b-b86f-17fc31bd90d8

import Theorems.hex_04.hex_47.Thm_Kyprianou_Ch06_WorkerA_realLevyTripletExists
import Theorems.hex_23.hex_c1.Thm_Kyprianou_Ch06_stableLaplaceLawNoPositiveLevyMass
import Theorems.hex_4c.hex_97.Thm_Kyprianou_Ch06_stableStrictUpwardPassageTransform
import Theorems.hex_5b.hex_d0.Thm_Kyprianou_Ch06_unitEntranceDiscountImpliesRegularity
import Theorems.hex_6c.hex_45.Thm_Kyprianou_Ch06_stableRunningMaximumContinuous
import Theorems.hex_e2.hex_58.Thm_Kyprianou_Ch06_runningMaximumAdaptedComplete
import Theorems.hex_85.hex_92.Thm_Kyprianou_Ch06_runningMaximumRegenerationFromClock
import Theorems.hex_55.hex_ba.Thm_Kyprianou_Ch06_continuousInverseImmediatePositiveRestart
import Theorems.hex_4a.hex_f9.Thm_Kyprianou_Ch06_maximumClockPlateauEquivalence
import Theorems.hex_16.hex_8c.Thm_Kyprianou_Ch06_continuousStieltjesSupportCongruence
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Mathlib.Tactic.Linarith
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open MeasureTheory Filter Set Kyprianou.Ch06
open scoped Topology

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (alpha : Real)
    (hAlpha : 1 < alpha ∧ alpha < 2)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : Real), 0 ≤ lambda →
      (∫ omega,
        Real.exp (lambda * X t omega) ∂P) =
        Real.exp ((t : Real) * (lambda ^ alpha)))
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    IsContinuousLocalTimeAtMaximum P F X
      (fun t w => (runningMaximum X t w).toNNReal) := by
  obtain ⟨b,sigma2,nu,hT⟩ := WorkerA.realLevyTripletExists P X hX
  have ha : 0 < alpha := by linarith [hAlpha.1]
  have hneg := stableLaplaceLawNoPositiveLevyMass P X alpha ha hX hStable b sigma2 nu hT
  have hp := stableStrictUpwardPassageTransform P X alpha ha hX hStable b sigma2 nu hT hneg
  have hunit : (∫ w, let t := firstEntranceTime X 0 (Ioi (0:ℝ)) w
      if t = ⊤ then (0:ℝ) else Real.exp (-(((t.untopD 0 : NNReal):ℝ))) ∂P) = 1 := by
    simpa using hp 1 0 zero_le_one le_rfl
  obtain ⟨hopen,hreg⟩ := unitEntranceDiscountImpliesRegularity P X hX hunit
  have hCad := Bridges.genericCadlag P X hX.2.2.2.2
  have hpath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      ∀ t, BddAbove ((fun s => X s w) '' Icc 0 t) := by
    filter_upwards [hCad,hX.2.1,hX.2.2.2.2] with w hc hz hr
    exact ⟨hz,fun t => (hr t).1,fun t => by
      simpa using Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun s => X s w) hc 1 t⟩
  have hC := stableRunningMaximumContinuous P X alpha ha hX hStable
  have hInv := ae_all_iff.mpr (fun q : ℚ =>
    continuousInverseImmediatePositiveRestart P F X L hL hComplete hreg hopen
      (hpath.mono fun _ hw => hw.2) (Real.toNNReal (q:ℝ)))
  obtain ⟨hF,hFR,hLa,hPath,hNonzero,hRegen,hCont,hMarked⟩ := hL
  let M : NNReal → Omega → NNReal := fun t w => (runningMaximum X t w).toNNReal
  have hMpath : ∀ᵐ w ∂P,
      Continuous (fun t => M t w) ∧ Monotone (fun t => M t w) ∧
      M 0 w = 0 ∧ HasLocalTimeSupportAtMaximum X M w := by
    filter_upwards [hpath,hC,hInv,hPath,hCont hreg] with w hw hcw hi hl hc
    obtain ⟨hz,hr,hb⟩ := hw
    have hmono : Monotone (fun t => runningMaximum X t w) := by
      intro s t hst
      apply csSup_le_csSup (hb t) (show ((fun u => X u w) '' Icc 0 s).Nonempty from
        ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩)
      exact image_mono (Icc_subset_Icc_right hst)
    have h0 : runningMaximum X 0 w = 0 := by simp [runningMaximum,hz]
    have hnonneg (t : NNReal) : 0 ≤ runningMaximum X t w := h0 ▸ hmono (show (0:NNReal) ≤ t from zero_le)
    have hMcoe (t : NNReal) : (M t w:ℝ) = runningMaximum X t w :=
      Real.coe_toNNReal _ (hnonneg t)
    have hmc : Continuous (fun t => M t w) := continuous_real_toNNReal.comp hcw
    have hmm : Monotone (fun t => M t w) := fun _ _ h => Real.toNNReal_le_toNNReal (hmono h)
    have hm0 : M 0 w = 0 := by simp [M,h0]
    refine ⟨hmc,hmm,hm0,?_⟩
    obtain ⟨f,hf,hfs⟩ := hl.2.2
    let g : StieltjesFunction NNReal := ⟨fun t => runningMaximum X t w,hmono,
      fun t => hcw.continuousAt.continuousWithinAt⟩
    have hfc : Continuous f := by
      have he : (fun t => f t) = fun t => (L t w:ℝ) := funext hf
      change Continuous (fun t => f t)
      rw [he]
      exact NNReal.continuous_coe.comp hc.1
    have hgc : Continuous g := hcw
    have he := maximumClockPlateauEquivalence X L w hr hb hl.2.1 hc.1 hcw
      ⟨f,hf,hfs⟩ hi
    have hsupp := continuousStieltjesSupportCongruence f g hfc hgc (fun a b hab => by
      change f a = f b ↔ runningMaximum X a w = runningMaximum X b w
      rw [hf,hf,NNReal.coe_inj]
      exact he a b hab)
    refine ⟨g,fun t => (hMcoe t).symm,?_⟩
    rw [hm0,NNReal.coe_zero,ENNReal.ofReal_zero,zero_smul,add_zero,← hsupp]
    rw [hc.2,NNReal.coe_zero,ENNReal.ofReal_zero,zero_smul,add_zero] at hfs
    exact hfs
  have hNonzeroM : ∃ t : NNReal, 0 < P {w | M t w ≠ 0} := by
    obtain ⟨t,ht⟩ := hNonzero
    have hEq : {w | L t w ≠ 0} =ᵐ[P] {w | M t w ≠ 0} := by
      filter_upwards [hpath,hC,hInv,hPath,hCont hreg] with w hw hcw hi hl hc
      have he := maximumClockPlateauEquivalence X L w hw.2.1 hw.2.2 hl.2.1 hc.1 hcw
        hl.2.2 hi 0 t zero_le
      have h0 : runningMaximum X 0 w = 0 := by simp [runningMaximum,hw.1]
      rw [hc.2,h0] at he
      have hm : 0 ≤ runningMaximum X t w := by
        rw [← hw.1]
        exact le_csSup (hw.2.2 t) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
      change (L t w ≠ 0) = (M t w ≠ 0)
      apply propext
      have hM : M t w = 0 ↔ runningMaximum X t w = 0 := by
        constructor
        · intro h
          have hh := congrArg (fun u : NNReal => (u:ℝ)) h
          simpa [M,Real.coe_toNNReal _ hm] using hh
        · intro h
          simp [M,h]
      exact not_congr ((eq_comm.trans he).trans (eq_comm.trans hM.symm))
    exact ⟨t,measure_congr hEq ▸ ht⟩
  exact ⟨hF,runningMaximumAdaptedComplete P F X hF hComplete hAdapted hpath,
    hMpath,hNonzeroM,runningMaximumRegenerationFromClock P F X L hRegen
      (hpath.mono fun _ hw => ⟨hw.1,hw.2.2⟩)⟩


