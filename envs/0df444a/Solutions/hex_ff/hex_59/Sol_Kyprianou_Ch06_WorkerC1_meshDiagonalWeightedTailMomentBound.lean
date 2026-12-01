-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.meshDiagonalWeightedTailMomentBound
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:04:45.864942+00:00
-- url     : https://prove2.me/submissions/75152dd3-2127-4465-86f6-7223cabd0f16

import Mathlib
import Theorems.hex_5f.hex_65.Thm_Kyprianou_Ch06_WorkerC1_greedyMeshWeightedTailBounds
import Theorems.hex_aa.hex_6b.Thm_Kyprianou_Ch06_WorkerC1_greedyMeshEpochsUnbounded
import Theorems.hex_a0.hex_4d.Thm_Kyprianou_Ch06_WorkerC1_commonRawGreedyMeshRestart
import Theorems.hex_89.hex_e8.Thm_Kyprianou_Ch06_WorkerC1_greedyMeshUnitMeanPotential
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
    (d c : Nat → NNReal) (hd : ∀ n, 0 < d n)
    (hc : ∀ n, 0 < c n) (hclim : Tendsto c atTop (nhds 0))
    (T : Nat → Nat → Omega → WithTop NNReal)
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (hNorm : ∀ n, c n = (1 - ∫ w, (if T n 1 w = ⊤ then 0 else
      Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P).toNNReal) :
    let D (n i : Nat) (w : Omega) : Real :=
      if T n i w = ⊤ then 0 else Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))
    ∀ n i, (∫ w, D n i w *
      ((c n : Real) * ∑' j, if T n i w ≤ T n j w then D n j w else 0) ∂P)
      ≤ ∫ w, (D n i w)^2 ∂P := by
  intro D n i
  obtain ⟨fm, -, fb, -, -, -⟩ := Kyprianou.Ch06.WorkerC1.extendedExponentialDiscountAlgebra
  obtain ⟨H, hHm, hRawT, hRestart⟩ := Kyprianou.Ch06.WorkerC1.commonRawGreedyMeshRestart
    P F X hX hF hComplete hAdapted hIndependentOfPast d T hT0 hRec
  have hcontact := Kyprianou.Ch06.WorkerC1.greedyEpochsAreMaximumContacts
    P F X hX hF hComplete d T hT0 hRec
  have hMean := Kyprianou.Ch06.WorkerC1.greedyMeshUnitMeanPotential P F X hX hF hComplete
    hAdapted hIndependentOfPast d c T hd hc hclim hT0 hRec hStop hNorm H hHm hRawT hRestart
  have hTm : ∀ j, Measurable (T n j) := by
    intro j
    apply measurable_of_Iic
    intro x
    induction x using WithTop.recTopCoe with
    | top => simp
    | coe t => exact hF.1.2 t _ (hStop n j t)
  have key := Kyprianou.Ch06.WorkerC1.greedyMeshWeightedTailBounds P F X hX hF hComplete
    hAdapted hIndependentOfPast d c T hd hc hclim hT0 hRec hStop hNorm H hHm hRawT hRestart
    hMean n (T n i) (hStop n i) (by filter_upwards [hcontact] with w hw using hw n i)
    Set.univ MeasurableSet.univ (fun s => by simpa using hStop n i s)
    (fun w a => T n i w ≤ a) (fun w a b hab h => h.trans hab)
    (fun j => measurableSet_le (hTm i) (hTm j))
    (Filter.Eventually.of_forall fun w =>
      ⟨fun j h => h, fun j h => (lt_of_not_ge h).le, fun _ => ⟨i, le_rfl⟩⟩)
    (fun s => if s = ⊤ then 0 else Real.exp (-(((s.untopD 0 : NNReal) : Real)))) fm fb
  simp only [Measure.restrict_univ] at key
  have h2 := key.2
  calc _ = _ := rfl
    _ ≤ _ := h2
    _ = ∫ w, (D n i w) ^ 2 ∂P := by
      apply integral_congr_ae; exact Filter.Eventually.of_forall fun w => by simp only [D]; ring
