-- Prove2me | Theorems.hex_33.hex_09.Thm_SubAddEnt_condExpFirstK_integrand_indep_low_coords
-- name    : SubAddEnt.condExpFirstK_integrand_indep_low_coords
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:51:43.068415+00:00
-- url     : https://prove2.me/theorems/330967e7-e170-5de7-9025-c372983c7afd
-- title:
--   Sub Add Ent: cond Exp First K integrand indep low coords
-- statement:
--   Helper: the integrand for condExpFirstK doesn't depend on coordinates 0, ..., k-1
--       when we've already substituted x for those coordinates.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L47-L55
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L47-L55

import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators EReal
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
omit [MeasurableSpace Ω]

theorem SubAddEnt.condExpFirstK_integrand_indep_low_coords (k : Fin (n + 1)) (f : (Fin n → Ω) → ℝ)
    (x : Fin n → Ω) (y w : Fin n → Ω)
    (hw : ∀ j : Fin n, k.val ≤ j.val → w j = y j) :
    f (fun j => if j.val < k.val then x j else y j) =
    f (fun j => if j.val < k.val then x j else w j) := by sorry
