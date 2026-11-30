-- Prove2me | Theorems.hex_31.hex_23.Thm_Kyprianou_Ch05_extendedStoppedMarkFutureProductV1
-- name    : Kyprianou.Ch05.extendedStoppedMarkFutureProductV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:41:29.63441+00:00
-- url     : https://prove2.me/theorems/3123b634-6920-515a-88db-5134d253c8e3
-- title:
--   extendedStoppedMarkFutureProductV1
-- statement:
--   The Chapter 3 restricted strong-Markov law gives each stopped-mark rectangle times the fresh path law. Product-measure uniqueness assembles the joint law for an arbitrary measurable mark.
-- source:
--   Kyprianou (2006), Chapter 5, Lemma 5.10

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.extendedStoppedMarkFutureProductV1
    {Omega B : Type} [MeasurableSpace Omega] [MeasurableSpace B]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → ℝ) (hX : IsLevyProcess X P)
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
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
      (Measure.map I (P.restrict D)).prod (Measure.map (fun w u => X u w) P) := by sorry
