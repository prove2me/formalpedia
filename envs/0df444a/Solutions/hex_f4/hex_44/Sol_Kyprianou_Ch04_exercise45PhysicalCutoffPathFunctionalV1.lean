-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45PhysicalCutoffPathFunctionalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:38:05.223496+00:00
-- url     : https://prove2.me/submissions/097441c9-0c81-4d50-b320-1abff4bb0426

import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
import Theorems.hex_b3.hex_96.Thm_Kyprianou_Ch04_exercise45PhysicalMarkBorelV1
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- The entire compensated finite-cutoff state is a universal measurable path functional. -/
theorem solution (ν : Measure ℝ) (b : ℝ) (T : NNReal) (e : ℝ) (he : 0 < e) :
    ∃ G : (NNReal → ℝ) → ℝ, Measurable G ∧
      ∀ (f l : NNReal → ℝ),
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t, 0 < t → Tendsto f (nhdsWithin t (Iio t)) (nhds (l t))) →
        let N := Kyprianou.Ch04.pathJumpMeasure (fun t (_ : Unit) => f t)
          (fun t (_ : Unit) => l t) ()
        IntegrableOn Prod.snd (Icc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|}) N →
        IntegrableOn Prod.snd (Icc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1}) N →
        G f = b * (T : ℝ) +
          (∫ z in Icc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|}, z.2 ∂N) +
          (∫ z in Icc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1}, z.2 ∂N) -
          (T : ℝ) * ∫ x in {x : ℝ | e < |x| ∧ |x| < 1}, x ∂ν := by
  let B : Set ℝ := {x | 1 ≤ |x|}
  let A : Set ℝ := {x | e < |x| ∧ |x| < 1}
  have hB : MeasurableSet B := measurableSet_le measurable_const continuous_abs.measurable
  have hA : MeasurableSet A := (measurableSet_lt measurable_const
    continuous_abs.measurable).inter (measurableSet_lt continuous_abs.measurable measurable_const)
  obtain ⟨G,hG,hRep⟩ := Kyprianou.Ch04.exercise45PhysicalMarkBorelV1 T B hB (by simp [B])
  obtain ⟨H,hH,hRep'⟩ := Kyprianou.Ch04.exercise45PhysicalMarkBorelV1 T A hA (by simp [A,he.not_gt])
  refine ⟨fun f => b * (T : ℝ) + G f + H f - (T : ℝ) * ∫ x in A, x ∂ν,
    ((measurable_const.add hG).add hH).sub measurable_const,?_⟩
  intro f l hf hl N hI hJ
  change b * (T : ℝ) + G f + H f - _ = _
  rw [hRep f l hf hl hI,hRep' f l hf hl hJ]
