-- Prove2me | solution 1 for SubAddEnt.f_mul_log_condExpExceptCoord_condExpFirstK_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:53:10.923817+00:00
-- url     : https://prove2.me/submissions/727d0542-ed72-448a-9e0d-19cfd1a84286

import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Theorems.hex_47.hex_65.Thm_SubAddEnt_f_mul_log_condExpFirstK_integrable
import Theorems.hex_f8.hex_e1.Thm_SubAddEnt_condExpFirstK_tower

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators EReal
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
namespace SubAddEnt
theorem _root_.solution (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f) (hf_nn : 0 ≤ᵐ[μˢ] f) (hf_int : Integrable f μˢ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ) :
    Integrable (fun x => f x *
        log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x)) μˢ := by
  -- By tower property: condExpFirstK i.castSucc f =ᵐ condExpExceptCoord i (condExpFirstK i.succ f)
  have h_tower := condExpFirstK_tower i f hf_meas hf_nn hf_int

  -- The target function is a.e. equal to f * log(condExpFirstK i.castSucc f)
  have h_ae_eq : (fun x => f x * log (condExpFirstK (μs := μs) i.castSucc f x)) =ᵐ[μˢ]
      (fun x => f x *
      log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x)) := by
    filter_upwards [h_tower] with x hx
    rw [hx]

  -- Apply integrability for f * log(condExpFirstK i.castSucc f)
  have hint := f_mul_log_condExpFirstK_integrable i.castSucc f hf_meas hf_nn hf_int hf_log_int
  exact hint.congr h_ae_eq
end SubAddEnt
