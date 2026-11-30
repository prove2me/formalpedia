-- Prove2me | Theorems.hex_0d.hex_51.Thm_SeveralComplexVariables_multiIndexDeriv_eq_factorial_smul_cauchyCoeff
-- name    : SeveralComplexVariables.multiIndexDeriv_eq_factorial_smul_cauchyCoeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:56.387134+00:00
-- url     : https://prove2.me/theorems/0d514f91-2a47-5203-bb0d-89c540d32d83
-- title:
--   Several Complex Variables: multi Index Deriv eq factorial smul cauchy Coeff
-- statement:
--   Mixed derivatives at the center are multi-index factorials times the Cauchy coefficients.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L268-L278
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L268-L278

module
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [CompleteSpace E]

theorem SeveralComplexVariables.multiIndexDeriv_eq_factorial_smul_cauchyCoeff {f : (Fin d → ℂ) → E}
    {c : Fin d → ℂ} {R : Fin d → ℝ} (hR : ∀ i, 0 < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i)) (m : Fin d → ℕ) :
    multiIndexDeriv m f c = (∏ i, (m i).factorial : ℂ) • polydiscCauchyCoeffWithRadii f c R m := by sorry
