-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.regenerativeSurvivalTailLawV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:44:40.529859+00:00
-- url     : https://prove2.me/submissions/ff8959e8-e574-4caf-9f45-4c6333832058

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal)
    (term : Omega → Option ExcursionMarkV2)
    (config : Omega → Measure (NNReal × ExcursionMarkV2))
    (hReg : ∀ (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))), MeasurableSet A → MeasurableSet B → P {w | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A ∧ ((if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)), term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2))) ∈ B} = P {w | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} * P {w | (life w, term w, config w) ∈ B})
    (s : NNReal) (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))) (hB : MeasurableSet B) :
    P {w : Omega | (s : WithTop NNReal) < life w ∧ ((if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)), term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2))) ∈ B} = P {w : Omega | (s : WithTop NNReal) < life w} * P {w : Omega | (life w, term w, config w) ∈ B} := by
  have h := hReg s Set.univ B MeasurableSet.univ hB
  have e1 : {w : Omega | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ (Set.univ : Set (Measure (NNReal × ExcursionMarkV2))) ∧ ((if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)), term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2))) ∈ B} = {w : Omega | (s : WithTop NNReal) < life w ∧ ((if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)), term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2))) ∈ B} := by
    ext w
    simp
  have e2 : {w : Omega | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ (Set.univ : Set (Measure (NNReal × ExcursionMarkV2)))} = {w : Omega | (s : WithTop NNReal) < life w} := by
    ext w
    simp
  rw [e1, e2] at h
  exact h
