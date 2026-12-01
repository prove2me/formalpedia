-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.meshRenewalOneStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:10:57.209974+00:00
-- url     : https://prove2.me/submissions/63be2ea1-609b-424f-b27a-8e053bff0961

import Mathlib
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_83.hex_d5.Thm_Kyprianou_Ch06_WorkerC1_stoppedDiscountWeightedIntegral
import Theorems.hex_1b.hex_1c.Thm_Kyprianou_Ch06_WorkerC1_extendedExponentialDiscountAlgebra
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
    (k : Nat) (i : Nat) :
    (∫ w, (if T k (i+1) w = ⊤ then (0:Real) else Real.exp (-(((T k (i+1) w).untopD 0 : NNReal):Real))) ∂P)
      = (∫ w, (if T k i w = ⊤ then (0:Real) else Real.exp (-(((T k i w).untopD 0 : NNReal):Real))) ∂P)
        * (∫ w, (if T k 1 w = ⊤ then (0:Real) else Real.exp (-(((T k 1 w).untopD 0 : NNReal):Real))) ∂P) := by
  obtain ⟨hfm,hfa,hfb,hf0,hftop,hfmul⟩ :=
    Kyprianou.Ch06.WorkerC1.extendedExponentialDiscountAlgebra
  let f (s : WithTop NNReal) : Real := if s = ⊤ then 0 else Real.exp (-(((s.untopD 0 : NNReal):Real)))
  change f ⊤ = 0 at hftop
  change f 0 = 1 at hf0
  change ∀ a b, f (a + b) = f a * f b at hfmul
  have hfm' : Measurable f := hfm
  let F' : Filtration NNReal (inferInstance : MeasurableSpace Omega) := ⟨F, hF.1.1, hF.1.2⟩
  let tau := T k i
  let t : Omega → NNReal := fun w => (tau w).untopD 0
  let Y : Omega → NNReal → Real := fun w u => X (t w + u) w - X (t w) w
  let g : (NNReal → Real) → Real := fun z => f (H k 1 z)
  have hg : Measurable g := hfm.comp (hHm k 1)
  have hTau : IsStoppingTime F' tau := hStop k i
  have ht : ∀ w, tau w ≠ ⊤ → tau w = ((t w : NNReal) : WithTop NNReal) := by
    intro w hw
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hw
    show tau w = (((tau w).untopD 0 : NNReal) : WithTop NNReal)
    rw [← hu, WithTop.untopD_coe]
  have hIndep : ∀ (s : NNReal) (k2 : Nat) (times : Fin k2 → NNReal)
      (A : Fin k2 → Set Real) (E : Set Omega),
      (∀ j, MeasurableSet (A j)) → MeasurableSet[F' s] E →
      P {w | w ∈ E ∧ (∀ j, X (s+times j) w-X s w ∈ A j)} =
        P E * P {w | ∀ j, X (times j) w ∈ A j} := by
    intro s k2 times A E hA hE
    have := hIndependentOfPast s k2 times A E hA hE
    simpa using this
  have hW := Kyprianou.Ch06.WorkerC1.stoppedDiscountWeightedIntegral P F' X hX hIndep tau hTau t ht Set.univ (fun s => by rw [Set.univ_inter]; exact hTau s) MeasurableSet.univ f g hfm hg hftop
  simp only [Measure.restrict_univ] at hW
  have hW' : (∫ w, f (tau w) * g (Y w) ∂P) = (∫ w, (if tau w = ⊤ then (0:Real) else Real.exp (-(((tau w).untopD 0 : NNReal):Real))) ∂P) * (∫ w, g (fun u => X u w) ∂P) := hW
  have hG : (fun w => g (fun u => X u w)) =ᵐ[P] (fun w => (if T k 1 w = ⊤ then (0:Real) else Real.exp (-(((T k 1 w).untopD 0 : NNReal):Real)))) := by
    filter_upwards [hRawT] with w hw
    show f (H k 1 (fun u => X u w)) = _
    rw [hw]
  have hE := hRestart tau (hStop k i) (hatt.mono fun w hw => hw k i)
  have he : (fun w => (if T k (i+1) w = ⊤ then (0:Real) else Real.exp (-(((T k (i+1) w).untopD 0 : NNReal):Real)))) =ᵐ[P] fun w => f (tau w) * g (Y w) := by
    filter_upwards [hE] with w hw
    by_cases hf : tau w = ⊤
    · have htop : T k (i+1) w = ⊤ := by
        have hh := hstep k i w
        change tau w + (d k : WithTop NNReal) ≤ _ at hh
        rw [hf, top_add] at hh
        exact top_le_iff.mp hh
      change f (T k (i+1) w) = f (tau w) * g (Y w)
      rw [htop, hf, hftop, zero_mul]
    · have hz := (hw hf).2 k 0
      rw [(hw hf).1 k] at hz
      have heq : T k (i+1) w = tau w + H k 1 (Y w) := (hRec k i w).trans hz.symm
      change f (T k (i+1) w) = f (tau w) * f (H k 1 (Y w))
      rw [heq]
      exact hfmul _ _
  rw [integral_congr_ae he, hW', integral_congr_ae hG]
