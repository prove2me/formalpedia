-- Prove2me | solution 1 for SubAddEnt.entropy_condExpExceptCoord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:51:18.380321+00:00
-- url     : https://prove2.me/submissions/fc0e9dde-ad2f-4a8b-ac3d-6e011cad10f2

import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Theorems.hex_ac.hex_7f.Thm_condExpExceptCoord_expectation


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
namespace SubAddEnt
theorem _root_.solution (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_int : Integrable f μˢ) :
    LogSobolev.entropy μˢ (condExpExceptCoord (μs := μs) i f) =
    integralCondExpMulLog (μs := μs) i f - (∫ x, f x ∂μˢ) * log (∫ x, f x ∂μˢ) := by
  unfold LogSobolev.entropy integralCondExpMulLog
  -- Use tower property: ∫ E^{(i)}[f] dμˢ = ∫ f dμˢ
  rw [condExpExceptCoord_expectation i f hf_int]
end SubAddEnt
