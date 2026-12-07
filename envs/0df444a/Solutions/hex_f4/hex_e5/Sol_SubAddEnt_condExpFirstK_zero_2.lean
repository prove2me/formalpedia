-- Prove2me | solution 2 for SubAddEnt.condExpFirstK_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:03:43.372483+00:00
-- url     : https://prove2.me/submissions/f93cf494-517e-42d8-89f8-57bdd4a9c4b5

import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
omit [∀ i, IsProbabilityMeasure (μs i)]
theorem solution (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω) :
    condExpFirstK (μs := μs) 0 f x = ∫ z, f z ∂μˢ := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
