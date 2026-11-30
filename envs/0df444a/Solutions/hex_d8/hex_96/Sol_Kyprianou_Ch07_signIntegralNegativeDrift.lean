-- Prove2me | solution 1 for Kyprianou.Ch07.signIntegralNegativeDrift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:11:36.325849+00:00
-- url     : https://prove2.me/submissions/42a0c6bd-738d-49a1-a6a8-2e20dc06d4d2

import Theorems.hex_c0.hex_19.Thm_Kyprianou_Ch06_levySignProbabilityMeasurable
import Theorems.hex_be.hex_65.Thm_Kyprianou_Ch06_levyUniformMeshIIDIncrements
import Theorems.hex_4c.hex_e2.Thm_Kyprianou_Ch07_Bridges_harmonicWeakSignSeriesPersistence
import Theorems.hex_33.hex_18.Thm_Kyprianou_Ch07_Bridges_largeTimeSignIntegralFiniteMesh
import Theorems.hex_24.hex_12.Thm_Kyprianou_Ch07_Bridges_levyMeshIncrementAndShiftLaws
import Theorems.hex_d6.hex_9d.Thm_Kyprianou_Ch07_Bridges_boundedAboveWalkWithNegativeStepDrifts
import Theorems.hex_02.hex_19.Thm_Kyprianou_Ch07_Bridges_negativeMeshDriftImpliesContinuousDrift
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hFinite : Kyprianou.Ch07.nonnegativeSignIntegral P X < ⊤) :
    Kyprianou.Ch07.DriftsToNegInfinity P X := by
  let f (t : Real) := P {w | 0≤X t.toNNReal w}
  have hf : Measurable f :=
    Kyprianou.Ch06.levySignProbabilityMeasurable P X hX.1
      (hX.2.2.2.2.mono fun w hw t => (hw t).1) (Ici 0) measurableSet_Ici
  obtain ⟨h,hh,hFin⟩ := Kyprianou.Ch07.Bridges.largeTimeSignIntegralFiniteMesh
    f hf 2 (by norm_num) hFinite
  have hh0 : 0<h := by linarith [hh.1]
  let h' := Real.toNNReal h
  have hh' : 0<h' := Real.toNNReal_pos.mpr (by linarith)
  let S (n : Nat) := X ((n:NNReal)*h')
  obtain ⟨hm,hZero,hRect⟩ := Kyprianou.Ch06.levyUniformMeshIIDIncrements P X hX h' hh'
  have hConv (n : Nat) : Real.toNNReal ((n+1:Real)*h)=((n+1:Nat):NNReal)*h' := by
    rw [Real.toNNReal_mul (by positivity : 0≤(n+1:Real))]
    congr 1
    push_cast
    norm_num
  have hEquiv := Kyprianou.Ch07.Bridges.harmonicWeakSignSeriesPersistence P S hm hZero hRect
  have hFin' : (∑' n : Nat, ENNReal.ofReal (1/(n+1:Real))*P {w | 0≤S (n+1) w})<⊤ := by
    have he : (∑' n : Nat, ENNReal.ofReal (1/(n+1:Real))*f ((n+1:Real)*h)) =
        (∑' n : Nat, ENNReal.ofReal (1/(n+1:Real))*P {w | 0≤S (n+1) w}) := by
      apply tsum_congr
      intro n
      dsimp [f,S]
      rw [hConv]
    exact he ▸ hFin
  have hP := hEquiv.1.mp hFin'
  let C : Set Omega := {w | ∀ j : Nat, 0<j → S j w<0}
  have hBdd : 0<P {w | BddAbove (range (fun k : Nat => S k w))} := by
    apply hP.trans_le
    apply measure_mono
    intro w hw
    refine ⟨max (S 0 w) 0,?_⟩
    rintro _ ⟨k,rfl⟩
    by_cases hk : k=0
    · rw [hk]
      exact le_max_left _ _
    · exact (hw k (Nat.pos_of_ne_zero hk)).le.trans (le_max_right _ _)
  have hNeg : 0<P {w | S 1 w-S 0 w<0} := by
    apply hP.trans_le
    apply measure_mono_ae
    filter_upwards [hZero] with w hz hw
    change S 1 w-S 0 w<0
    change S 0 w = 0 at hz
    rw [hz,sub_zero]
    exact hw 1 (by norm_num)
  obtain ⟨hi,hId,hShift⟩ := Kyprianou.Ch07.Bridges.levyMeshIncrementAndShiftLaws P X hX h'
  have hs := Kyprianou.Ch07.Bridges.boundedAboveWalkWithNegativeStepDrifts P S hm hZero hi
    (fun i => (hId i).trans (hId 0).symm) hShift hNeg hBdd
  exact Kyprianou.Ch07.Bridges.negativeMeshDriftImpliesContinuousDrift P X hX h' hh' hs
