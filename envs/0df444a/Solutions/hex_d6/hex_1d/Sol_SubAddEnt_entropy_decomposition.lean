-- Prove2me | solution 1 for SubAddEnt.entropy_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:52:27.619805+00:00
-- url     : https://prove2.me/submissions/e9fb6a4a-9af4-4298-9fb3-2ddf0ca1f6f2

import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Theorems.hex_01.hex_f1.Thm_SubAddEnt_integral_condEntExceptCoord
import Theorems.hex_e5.hex_a0.Thm_SubAddEnt_entropy_condExpExceptCoord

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
    (hf_int : Integrable f μˢ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ)
    (hEf_log_int : Integrable (fun x => condExpExceptCoord (μs := μs) i f x *
                                        log (condExpExceptCoord (μs := μs) i f x)) μˢ) :
    LogSobolev.entropy μˢ f =
    ∫ x, condEntExceptCoord (μs := μs) i f x ∂μˢ +
    LogSobolev.entropy μˢ (condExpExceptCoord (μs := μs) i f) := by
  -- LHS = ∫ f log f - (∫ f) * log(∫ f)
  -- RHS = (∫ f log f - ∫ E[f] log E[f]) + (∫ E[f] log E[f] - (∫ f) * log(∫ f))
  -- These are equal by cancellation
  rw [integral_condEntExceptCoord i f hf_log_int hEf_log_int]
  rw [entropy_condExpExceptCoord i f hf_int]
  unfold LogSobolev.entropy
  ring
end SubAddEnt
