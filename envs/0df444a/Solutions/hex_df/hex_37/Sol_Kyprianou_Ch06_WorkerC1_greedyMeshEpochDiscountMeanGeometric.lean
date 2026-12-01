-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.greedyMeshEpochDiscountMeanGeometric
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:03:29.842172+00:00
-- url     : https://prove2.me/submissions/5f652322-4d58-4d4d-a407-966fb6409d48

import Mathlib
import Theorems.hex_83.hex_d5.Thm_Kyprianou_Ch06_WorkerC1_stoppedDiscountWeightedIntegral
import Theorems.hex_a0.hex_4d.Thm_Kyprianou_Ch06_WorkerC1_commonRawGreedyMeshRestart
import Theorems.hex_29.hex_d4.Thm_Kyprianou_Ch06_WorkerC1_greedyEpochsAreMaximumContacts
import Theorems.hex_1b.hex_1c.Thm_Kyprianou_Ch06_WorkerC1_extendedExponentialDiscountAlgebra
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06



theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega), (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧ ∀ i : Fin k,
        X (s + times i) omega - X s omega ∈ A i} =
      P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (d : Nat → NNReal) (T : Nat → Nat → Omega → WithTop NNReal)
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (n : Nat) :
    let D (j : Nat) (w : Omega) : Real :=
      if T n j w = ⊤ then 0 else Real.exp (-(((T n j w).untopD 0 : NNReal) : Real))
    ∀ k, (∫ w, D k w ∂P) = (∫ w, D 1 w ∂P)^k := by
  intro D
  obtain ⟨fm, -, -, f0, fTop, fmul⟩ := Kyprianou.Ch06.WorkerC1.extendedExponentialDiscountAlgebra
  set f : WithTop NNReal → Real := fun s =>
    if s = ⊤ then 0 else Real.exp (-(((s.untopD 0 : NNReal) : Real))) with hfdef
  have hD : ∀ j w, D j w = f (T n j w) := fun j w => rfl
  obtain ⟨H, hHm, hRawT, hRestart⟩ := Kyprianou.Ch06.WorkerC1.commonRawGreedyMeshRestart
    P F X hX hF hComplete hAdapted hIndependentOfPast d T hT0 hRec
  have hcontact := Kyprianou.Ch06.WorkerC1.greedyEpochsAreMaximumContacts
    P F X hX hF hComplete d T hT0 hRec
  let F' : Filtration NNReal (inferInstance : MeasurableSpace Omega) :=
    ⟨F, hF.1.1, hF.1.2⟩
  have hD1 : (∫ w, D 1 w ∂P) = ∫ w, f (H n 1 (fun u => X u w)) ∂P := by
    apply integral_congr_ae
    filter_upwards [hRawT] with w hw
    rw [hD, hw n 1]
  intro k
  induction k with
  | zero =>
    simp only [pow_zero]
    have : ∀ w, D 0 w = 1 := fun w => by rw [hD, hT0]; exact f0
    simp [this]
  | succ k ih =>
    -- restart at T n k
    have hR := hRestart (T n k) (hStop n k) (by
      filter_upwards [hcontact] with w hw using hw n k)
    have hstep : ∀ᵐ w ∂P, D (k+1) w =
        f (T n k w) * f (H n 1 (fun u => X ((T n k w).untopD 0 + u) w - X ((T n k w).untopD 0) w)) := by
      filter_upwards [hR] with w hw
      rw [hD]
      by_cases htop : T n k w = ⊤
      · have hk1 : T n (k+1) w = ⊤ := by
          rw [hRec, htop]
          simp only [top_add, sInf_eq_top]
          rintro _ ⟨r, ⟨hr, -⟩, rfl⟩
          exact absurd hr (not_top_lt)
        rw [hk1, htop]; simp [f]
      · obtain ⟨h0, h1⟩ := hw htop
        have e := h1 n 0
        simp only at h0 e
        rw [h0] at e
        rw [hRec n k w, ← e, fmul]
    rw [integral_congr_ae hstep, pow_succ, ← ih]
    have key := Kyprianou.Ch06.WorkerC1.stoppedDiscountWeightedIntegral P F' X hX
      hIndependentOfPast (T n k) (hStop n k) (fun w => (T n k w).untopD 0)
      (fun w hw => by obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hw; rw [← hx]; rfl) Set.univ
      (fun s => by simpa using hStop n k s) MeasurableSet.univ f
      (fun z => f (H n 1 z)) fm (fm.comp (hHm n 1)) fTop
    simp only [Measure.restrict_univ] at key
    rw [key, hD1]
