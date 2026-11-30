-- Prove2me | solution 1 for expectation_sq_diff_eq_expectation_condVar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:55:09.352242+00:00
-- url     : https://prove2.me/submissions/d3385c36-b85d-4b9e-8f5b-90051afe8a7e

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Theorems.hex_ac.hex_0f.Thm_map_update_prod_pi
import Theorems.hex_65.hex_01.Thm_integral_update_eq_integral

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
variable (f : (Fin n → Ω) → ℝ)
theorem _root_.solution (i : Fin n) (_hf : Integrable f μˢ)
    (hf2 : Integrable (fun x => (f x - condExpExceptCoord (μs := μs) i f x)^2) μˢ) :
    ∫ x, (f x - condExpExceptCoord (μs := μs) i f x)^2 ∂μˢ =
    ∫ x, condVarExceptCoord (μs := μs) i f x ∂μˢ := by
  unfold condVarExceptCoord
  have hconst : ∀ x y, condExpExceptCoord (μs := μs) i f (Function.update x i y) =
                       condExpExceptCoord (μs := μs) i f x := fun x y => by
    simp only [condExpExceptCoord, Function.update_idem]
  set G := fun z : Fin n → Ω => (f z - condExpExceptCoord (μs := μs) i f z)^2 with hG_def
  have hG_eq : ∀ x y, (f (Function.update x i y) - condExpExceptCoord (μs := μs) i f x)^2 =
                      G (Function.update x i y) := fun x y => by
    simp only [hG_def, hconst]
  simp_rw [hG_eq]
  symm
  rw [integral_integral_swap]
  · simp_rw [integral_update_eq_integral i G hf2]
  · have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2)
               (μˢ.prod (μs i)) μˢ := by
      constructor
      · exact measurable_update' (a := i)
      · have hg : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) :=
          (measurable_update' (a := i)).comp measurable_swap
        calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) (μˢ.prod (μs i))
          _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1)
              (Measure.map Prod.swap (μˢ.prod (μs i))) := (Measure.map_map hg measurable_swap).symm
          _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) ((μs i).prod μˢ) := by
              rw [Measure.prod_swap]
          _ = μˢ := map_update_prod_pi i
    exact hmp.integrable_comp hf2.aestronglyMeasurable |>.mpr hf2
