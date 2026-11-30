-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.generalStoppedMarkedProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:52:34.846273+00:00
-- url     : https://prove2.me/submissions/c3189157-978d-4d98-a0eb-ca7fe72a47a8

import Mathlib
import Theorems.hex_42.hex_47.Thm_Kyprianou_Ch06_WorkerC_generalStoppedLevyPathLaw
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega B : Type} [MeasurableSpace Omega] [MeasurableSpace B]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hIndependent : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set Real) (E : Set Omega),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] E →
      P {w | w ∈ E ∧ (∀ i, X (s+times i) w-X s w ∈ A i)} =
        P E * P {w | ∀ i, X (times i) w ∈ A i})
    (tau : Omega → WithTop NNReal) (hTau : IsStoppingTime F tau)
    (t : Omega → NNReal) (ht : ∀ w, tau w ≠ ⊤ → tau w = (t w : WithTop NNReal))
    (A : Set Omega) (hA : ∀ s : NNReal, MeasurableSet[F s]
      (A ∩ {w | tau w ≤ (s : WithTop NNReal)}))
    (I : Omega → B) (hI : Measurable I)
    (hStopped : ∀ C : Set B, MeasurableSet C → ∀ s : NNReal,
      MeasurableSet[F s] (I ⁻¹' C ∩ {w | tau w ≤ (s : WithTop NNReal)})) :
    let D := A ∩ {w | tau w ≠ ⊤}
    let Y := fun w u => X (t w + u) w - X (t w) w
    Measure.map (fun w => (I w,Y w)) (P.restrict D) =
      (Measure.map I (P.restrict D)).prod (Measure.map (fun w u => X u w) P) := by
  classical
  let O : Set Omega := {w | tau w ≠ ⊤}
  let D := A ∩ O
  let Y : Omega → (NNReal → ℝ) := fun w u => X (t w+u) w-X (t w) w
  let V : Omega → (NNReal → ℝ) := fun w u => X u w
  have hV : AEMeasurable V P := (measurable_pi_lambda _ hX.1).aemeasurable
  letI : IsProbabilityMeasure (P.map V) := Measure.isProbabilityMeasure_map hV
  have h := Kyprianou.Ch06.WorkerC.generalStoppedLevyPathLaw P F X hX hIndependent tau hTau t ht
  have hY : AEMeasurable Y (P.restrict D) :=
    h.1.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  have hLaw (C : Set B) (hC : MeasurableSet C) :
      Measure.map Y (P.restrict (I ⁻¹' C ∩ D)) =
        P (I ⁻¹' C ∩ D) • P.map V := by
    have hs (s : NNReal) : MeasurableSet[F s]
        ((I ⁻¹' C ∩ A) ∩ {w | tau w ≤ (s : WithTop NNReal)}) := by
      have he : (I ⁻¹' C ∩ A) ∩ {w | tau w ≤ (s : WithTop NNReal)} =
          (I ⁻¹' C ∩ {w | tau w ≤ (s : WithTop NNReal)}) ∩
          (A ∩ {w | tau w ≤ (s : WithTop NNReal)}) := by ext w; simp; tauto
      rw [he]
      exact (hStopped C hC s).inter (hA s)
    simpa only [D,O,inter_assoc] using h.2 (I ⁻¹' C ∩ A) hs
  change Measure.map (fun w => (I w,Y w)) (P.restrict D) =
    (Measure.map I (P.restrict D)).prod (P.map V)
  symm
  apply Measure.prod_eq
  intro C E hC hE
  have hY' : AEMeasurable Y (P.restrict (I ⁻¹' C ∩ D)) :=
    hY.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  have hIE : AEMeasurable (fun w => (I w,Y w)) (P.restrict D) := hI.aemeasurable.prodMk hY
  rw [Measure.map_apply_of_aemeasurable hIE (hC.prod hE),
    Measure.map_apply hI hC, Measure.restrict_apply (hI hC)]
  have hv := congrArg (fun m : Measure (NNReal → ℝ) => m E) (hLaw C hC)
  rw [Measure.map_apply_of_aemeasurable hY' hE,Measure.smul_apply,smul_eq_mul] at hv
  rw [Measure.restrict_apply₀ (hY'.nullMeasurable hE)] at hv
  rw [Measure.restrict_apply₀ (hIE.nullMeasurable (hC.prod hE))]
  rw [← hv]
  congr 1
  ext w
  simp [and_assoc,and_left_comm,and_comm]

