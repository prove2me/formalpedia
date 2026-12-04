-- Prove2me | solution 1 for actualRegularAdmissibleMaximumClockHasCompatibleFiltrationOnCompletionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:26:09.627286+00:00
-- url     : https://prove2.me/submissions/1361332c-fc63-43fa-b2de-afc893fcee2a

import Theorems.hex_60.hex_d2.Thm_realLevyProcessPullsBackAlongMeasurePreservingV1
import Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
import Theorems.hex_e7.hex_ec.Thm_canonicalRegularClockWithCompleteLevyFiltrationV1
import Theorems.hex_8f.hex_59.Thm_admissibleMaximumClockTransfersToReferenceFiltrationUnderScaleV1
import Theorems.hex_ab.hex_1f.Thm_admissibleLocalTimePreservedByMeasureCompletionV1
import Theorems.hex_46.hex_f8.Thm_continuousAdmissibleMaximumClocksDifferentFiltrationsProportionalV1
import Mathlib.MeasureTheory.Measure.Map
open MeasureTheory Filter Set ProbabilityTheory Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hRegular : IsRegularFor P X 0 (Ici 0))
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L) :
    let X' (t : NNReal) (w : NullMeasurableSpace Omega P) := X t w
    let L' (t : NNReal) (w : NullMeasurableSpace Omega P) := L t w
    IsRealLevyProcess P.completion X' ∧
    ∃ G : Filtration NNReal (inferInstance : MeasurableSpace (NullMeasurableSpace Omega P)),
      IsAdmissibleLocalTimeAtMaximum P.completion (fun t => G t) X' L' ∧
      (∀ (t : NNReal) (B : Set (NullMeasurableSpace Omega P)), P.completion B = 0 →
        @MeasurableSet (NullMeasurableSpace Omega P) (G t) B) ∧
      (∀ t : NNReal, @Measurable (NullMeasurableSpace Omega P) ℝ (G t) inferInstance (X' t)) ∧
      (∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal)
          (A : Fin k → Set Real) (B : Set (NullMeasurableSpace Omega P)),
        (∀ i, MeasurableSet (A i)) → @MeasurableSet (NullMeasurableSpace Omega P) (G s) B →
        P.completion {w | w ∈ B ∧
          (∀ i : Fin k, X' (s + times i) w - X' s w ∈ A i)} =
          P.completion B * P.completion {w | ∀ i : Fin k, X' (times i) w ∈ A i}) := by
  classical
  letI : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  let pi : NullMeasurableSpace Omega P → Omega := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi P.completion = P := by
    ext B hB
    rw [Measure.map_apply hpi hB]
    rfl
  let X' (t : NNReal) (w : NullMeasurableSpace Omega P) := X t w
  let L' (t : NNReal) (w : NullMeasurableSpace Omega P) := L t w
  let F' (t : NNReal) : MeasurableSpace (NullMeasurableSpace Omega P) := F t
  have hX' : IsRealLevyProcess P.completion X' :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P P.completion pi ⟨hpi,hmap⟩ X hX
  have hL' : IsAdmissibleLocalTimeAtMaximum P.completion F' X' L' :=
    admissibleLocalTimePreservedByMeasureCompletionV1 P F X L hL
  have hRegular' : IsRegularFor P.completion X' 0 (Ici 0) := hRegular
  obtain ⟨G,L₀,hNat,hL₀,hCont₀,hG,hAdapt⟩ :=
    canonicalRegularClockWithCompleteLevyFiltrationV1 P.completion X' hX' hRegular'
  obtain ⟨c,_,hScale⟩ := continuousAdmissibleMaximumClocksDifferentFiltrationsProportionalV1
    P.completion (fun t => G t) F' X' L₀ L' hX' hL₀ hL' hCont₀ (hL'.2.2.2.2.2.2.1 hRegular')
  have hLG := admissibleMaximumClockTransfersToReferenceFiltrationUnderScaleV1
    P.completion F' (fun t => G t) X' L' L₀ hL' hL₀ hG c hScale
  exact ⟨hX',G,hLG,hG,hAdapt,completedNaturalFiltrationFutureRectanglesV1 P.completion G X' hX' hNat⟩
