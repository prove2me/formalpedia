-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.positiveTailBoundedContacts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T16:46:30.54513+00:00
-- url     : https://prove2.me/submissions/422edcd3-a2ce-4f09-9aeb-2d242a8995e5

import Theorems.hex_b4.hex_c9.Thm_Kyprianou_Ch06_WorkerC_positiveLevyTailAtArbitraryLevels
import Theorems.hex_1a.hex_78.Thm_Kyprianou_Ch06_WorkerC_delayedOpenLevelStopAndValue
import Theorems.hex_e5.hex_3a.Thm_Kyprianou_Ch06_WorkerC_boundedPathsLateLevelVisitsNull
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Process.Stopping
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- A bounded Lévy path with a positive marginal tail cannot keep
returning to its running maximum arbitrarily late. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependent : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {w | w ∈ B ∧ ∀ i, X (s+times i) w-X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hPos : ∃ u : NNReal, ∃ δ : Real, 0 < δ ∧ 0 < P {w | δ < X u w})
    (hBound : ∀ᵐ w ∂P, BddAbove (range (fun t => X t w))) :
    ∀ᵐ w ∂P, ∃ b : NNReal, MaximumContactTimes X w ⊆ Iic b := by
  classical
  letI : P.IsComplete := ⟨fun A hA => hF.1.2 0 A (hComplete 0 A hA)⟩
  let G : Filtration NNReal (inferInstance : MeasurableSpace Omega) :=
    ⟨F,hF.1.1,hF.1.2⟩
  let T (n : Nat) (w : Omega) : WithTop NNReal :=
    sInf ((fun v : NNReal => (v : WithTop NNReal)) ''
      {v | (n : NNReal) ≤ v ∧ (-1 : Real) < X v w})
  have ht (n : Nat) := Kyprianou.Ch06.WorkerC.delayedOpenLevelStopAndValue
    P F X hX hF hComplete hAdapted (n : NNReal) (-1)
  have hstop (n : Nat) : IsStoppingTime G (T n) := (ht n).1
  have hdelay (n : Nat) (w : Omega) :
      ((n : NNReal) : WithTop NNReal) ≤ T n w := by
    apply le_sInf
    rintro _ ⟨v,hv,rfl⟩
    exact WithTop.coe_le_coe.mpr hv.1
  have hvalue : ∀ᵐ w ∂P, ∀ n, T n w ≠ ⊤ → (-1 : Real) ≤ X ((T n w).untopD 0) w := by
    have h : ∀ n : Nat, ∀ᵐ w ∂P,
        T n w ≠ ⊤ → (-1 : Real) ≤ X ((T n w).untopD 0) w := by
      intro n
      filter_upwards [(ht n).2] with w hw
      exact fun hf => (hw hf).2
    exact ae_all_iff.mpr h
  have hnull (K : Nat) :
      P {w | (∀ t, X t w ≤ (K : Real)) ∧ ∀ n, T n w ≠ ⊤} = 0 := by
    obtain ⟨u,hu⟩ := Kyprianou.Ch06.WorkerC.positiveLevyTailAtArbitraryLevels
      P F X hAdapted hIndependent hPos ((K : Real)-(-1))
    exact Kyprianou.Ch06.WorkerC.boundedPathsLateLevelVisitsNull
      P G X hX hAdapted hIndependent K (-1) u hu T hstop hdelay hvalue
  have hgood : ∀ᵐ w ∂P, ∀ K : Nat,
      ¬ ((∀ t, X t w ≤ (K : Real)) ∧ ∀ n, T n w ≠ ⊤) := by
    apply ae_all_iff.mpr
    intro K
    rw [ae_iff]
    simpa using hnull K
  filter_upwards [hgood,hBound,hX.2.1] with w hw hb hz
  obtain ⟨b,hb⟩ := hb
  obtain ⟨K,hK⟩ := exists_nat_gt b
  have hbound (t : NNReal) : X t w ≤ (K : Real) :=
    (hb ⟨t,rfl⟩).trans hK.le
  have hn : ∃ n, T n w = ⊤ := by
    by_contra! hn
    exact hw K ⟨hbound,hn⟩
  obtain ⟨n,hn⟩ := hn
  refine ⟨n,fun t ht => ?_⟩
  change t ≤ (n : NNReal)
  by_contra! hnt
  have hx : 0 ≤ X t w := by
    change X t w = runningMaximum X t w at ht
    rw [ht]
    unfold runningMaximum
    have hbb : BddAbove ((fun u => X u w) '' Icc 0 t) :=
      ⟨K,fun y ⟨u,_,he⟩ => he ▸ hbound u⟩
    have h := le_csSup hbb (show X 0 w ∈ (fun u => X u w) '' Icc 0 t from ⟨0,⟨le_rfl,zero_le⟩,rfl⟩)
    simpa only [hz] using h
  have hle : T n w ≤ (t : WithTop NNReal) :=
    sInf_le ⟨t,⟨hnt.le,by linarith⟩,rfl⟩
  rw [hn] at hle
  exact WithTop.coe_ne_top (top_unique hle)
