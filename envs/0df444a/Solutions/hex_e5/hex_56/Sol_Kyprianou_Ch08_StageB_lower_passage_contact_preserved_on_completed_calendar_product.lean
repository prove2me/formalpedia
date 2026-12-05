-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.lower_passage_contact_preserved_on_completed_calendar_product
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:16:23.603705+00:00
-- url     : https://prove2.me/submissions/f0ef07df-0dad-4c2d-8254-9d87f08a6f43

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_6e.hex_9a.Thm_Kyprianou_Ch08_StageB_lower_passage_contact_eq_reflected_creeping
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch05
open scoped NNReal ENNReal

/-- The strict lower contact is an original-path event: adjoining and
completing the independent calendar coordinate does not change it. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ≥0 → Ω → ℝ) (hp : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω)
    (a : ℝ) :
    let Q := P.prod (expMeasure 1)
    let C := NullMeasurableSpace (Ω × ℝ) Q
    (P {ω | postPassageValue X (tauMinus X (-a) ω) ω = some (-a)}).toReal =
      creepingProbability Q.completion (fun t (z : C) => -Y t z.1)
        (fun _ => (⊤ : WithTop ℝ≥0)) a := by
  let Q := P.prod (expMeasure 1)
  let C := NullMeasurableSpace (Ω × ℝ) Q
  let X' : ℝ≥0 → C → ℝ := fun t z => X t z.1
  let Y' : ℝ≥0 → C → ℝ := fun t z => Y t z.1
  haveI hpE : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have hp' : ∀ᵐ z : C ∂Q.completion, ∀ t, Y' t z = X' t z := by
    change ∀ᵐ z : Ω × ℝ ∂Q, ∀ t, Y t z.1 = X t z.1
    apply ae_of_ae_map (μ := Q) (f := Prod.fst)
      (p := fun w : Ω => ∀ t, Y t w = X t w) measurable_fst.aemeasurable
    rwa [(measurePreserving_fst (μ := P) (ν := expMeasure 1)).map_eq]
  let S : Set Ω :=
    {ω | postPassageValue X (tauMinus X (-a) ω) ω = some (-a)}
  have hclock (z : C) : tauMinus X' (-a) z = tauMinus X (-a) z.1 := rfl
  have hval (z : C) (t : WithTop ℝ≥0) :
      postPassageValue X' t z = postPassageValue X t z.1 := by
    cases t using WithTop.recTopCoe <;> rfl
  calc
    _ = (Q.completion {z | postPassageValue X' (tauMinus X' (-a) z) z = some (-a)}).toReal := by
      have hset :
          {z : C | postPassageValue X' (tauMinus X' (-a) z) z = some (-a)}
            = S ×ˢ (univ : Set ℝ) := by
        ext z
        change _ ↔ z.1 ∈ S ∧ z.2 ∈ (univ : Set ℝ)
        simp [hclock, hval, S]
      change (P S).toReal = _
      rw [hset, Measure.completion_apply, Measure.prod_prod, measure_univ, mul_one]
    _ = _ := lower_passage_contact_eq_reflected_creeping Q.completion X' Y' hp' a
