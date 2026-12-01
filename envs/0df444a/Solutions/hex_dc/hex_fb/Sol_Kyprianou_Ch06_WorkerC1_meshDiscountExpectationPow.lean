-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.meshDiscountExpectationPow
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:24:47.23381+00:00
-- url     : https://prove2.me/submissions/fced80d2-9b08-4f4e-9789-ef260df8b18c

import Mathlib
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_ca.hex_08.Thm_Kyprianou_Ch06_WorkerC1_meshRenewalOneStep
import Theorems.hex_39.hex_fb.Thm_Kyprianou_Ch06_WorkerC1_renewalExpectationPow
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06
open Set ProbabilityTheory
open scoped Topology

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (d : Nat → NNReal) (T : Nat → Nat → Omega → WithTop NNReal)
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (H : Nat → Nat → (NNReal → Real) → WithTop NNReal)
    (hHm : ∀ n i, Measurable (H n i))
    (hRawT : ∀ᵐ w ∂P, ∀ n i, H n i (fun t => X t w) = T n i w)
    (hRestart : ∀ (tau : Omega → WithTop NNReal), IsStopTime F tau →
        (∀ᵐ w ∂P, tau w ≠ ⊤ → (tau w).untopD 0 ∈ MaximumContactTimes X w) →
        ∀ᵐ w ∂P, tau w ≠ ⊤ →
          let Y := fun u => X ((tau w).untopD 0+u) w-X ((tau w).untopD 0) w
          let y := fun n i => tau w + H n i Y
          (∀ n, y n 0 = tau w) ∧
          ∀ n i, y n (i+1) = sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
            {r | y n i + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
              r ∈ MaximumContactTimes X w}))
    (hatt : ∀ᵐ w ∂P, ∀ n i, T n i w ≠ ⊤ →
      (T n i w).untopD 0 ∈ MaximumContactTimes X w)
    (hstep : ∀ n i w, T n i w + (d n : WithTop NNReal) ≤ T n (i + 1) w)
    (k : Nat) :
    ∀ i : Nat, (∫ w, (if T k i w = ⊤ then (0:Real) else Real.exp (-(((T k i w).untopD 0 : NNReal):Real))) ∂P)
      = (∫ w, (if T k 1 w = ⊤ then (0:Real) else Real.exp (-(((T k 1 w).untopD 0 : NNReal):Real))) ∂P) ^ i := by
  classical
  let e : Nat → Real := fun i => ∫ w, (if T k i w = ⊤ then (0:Real) else Real.exp (-(((T k i w).untopD 0 : NNReal):Real))) ∂P
  let a : Real := e 1
  have hE0 : e 0 = 1 := by
    simp only [e]
    have hone : (fun w : Omega => (if T k 0 w = ⊤ then (0:Real) else Real.exp (-(((T k 0 w).untopD 0 : NNReal):Real)))) = fun _ => (1:Real) := by
      funext w
      rw [hT0 k w]
      simp
    rw [hone]
    simp
  have hseq : ∀ i, e (i + 1) = e i * a := by
    intro i
    simp only [e, a]
    exact Kyprianou.Ch06.WorkerC1.meshRenewalOneStep P F X hX hF hIndependentOfPast d T hT0 hRec hStop H hHm hRawT hRestart hatt hstep k i
  exact Kyprianou.Ch06.WorkerC1.renewalExpectationPow e a hE0 hseq
