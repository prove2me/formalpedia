-- Prove2me | solution 1 for Kyprianou.Ch06.continuousKilledTimeRectangle
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:36:30.716168+00:00
-- url     : https://prove2.me/submissions/d560a117-7b2c-4ed7-9bfe-df7ba81f2033

import Theorems.hex_f5.hex_52.Thm_Kyprianou_Ch06_continuousKilledTimeRectangleOnCompleteSpace
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Remove the completeness assumption by transporting the original clock
and its regeneration law unchanged to the measure completion. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hc : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) :
    ∀ (s t : NNReal) (A : Set (NNReal × ℝ)) (B : Set NNReal),
      MeasurableSet A → MeasurableSet B →
      P {w | inverseLocalTime L (s+t) w ≠ ⊤ ∧
        (((inverseLocalTime L s w).untopD 0,
          runningMaximum X ((inverseLocalTime L s w).untopD 0) w) ∈ A ∧
        (inverseLocalTime L (s+t) w).untopD 0 -
          (inverseLocalTime L s w).untopD 0 ∈ B)} =
      P {w | inverseLocalTime L s w ≠ ⊤ ∧
        ((inverseLocalTime L s w).untopD 0,
          runningMaximum X ((inverseLocalTime L s w).untopD 0) w) ∈ A} *
      P {w | inverseLocalTime L t w ≠ ⊤ ∧
        (inverseLocalTime L t w).untopD 0 ∈ B} := by
  let Xc : NNReal → NullMeasurableSpace Omega P → ℝ := X
  let Lc : NNReal → NullMeasurableSpace Omega P → NNReal := L
  let Fc : NNReal → MeasurableSpace (NullMeasurableSpace Omega P) := F
  let _ : IsProbabilityMeasure P.completion := ⟨show P univ = 1 from measure_univ⟩
  have hmap (f : Omega → ℝ) (hf : Measurable f) :
      P.completion.map (fun w : NullMeasurableSpace Omega P => f w) = P.map f := by
    have hm : Measurable (fun w : NullMeasurableSpace Omega P => f w) :=
      fun _ hs => (hf hs).nullMeasurableSet
    ext A hA
    rw [Measure.map_apply hm hA,Measure.map_apply hf hA]
    rfl
  have hXc : IsRealLevyProcess P.completion Xc := by
    refine ⟨fun t _ h => (hX.1 t h).nullMeasurableSet,hX.2.1,?_,hX.2.2.2.1,hX.2.2.2.2⟩
    intro s t
    change P.completion.map (fun w : NullMeasurableSpace Omega P => X (s+t) w-X s w) =
      P.completion.map (fun w : NullMeasurableSpace Omega P => X t w)
    calc
      _ = P.map (fun w => X (s+t) w-X s w) :=
        hmap (fun w => X (s+t) w-X s w) ((hX.1 (s+t)).sub (hX.1 s))
      _ = P.map (X t) := hX.2.2.1 s t
      _ = _ := (hmap (X t) (hX.1 t)).symm
  have hFc : IsFiltration Fc := by
    refine ⟨hL.1.1,?_⟩
    intro t A hA
    exact (hL.1.2 t A hA).nullMeasurableSet
  have hLc : IsAdmissibleLocalTimeAtMaximum P.completion Fc Xc Lc := by
    refine ⟨hFc,hL.2.1,hL.2.2.1,hL.2.2.2.1,hL.2.2.2.2.1,
      hL.2.2.2.2.2.1,hL.2.2.2.2.2.2.1,?_⟩
    intro hir
    obtain ⟨lambda,hl,marks,hm,hTail,hInd,hCross,hCount⟩ := hL.2.2.2.2.2.2.2 hir
    exact ⟨lambda,hl,marks,fun i _ h => (hm i h).nullMeasurableSet,
      hTail,hInd,hCross,hCount⟩
  exact continuousKilledTimeRectangleOnCompleteSpace P.completion Xc hXc Lc Fc hLc hc
