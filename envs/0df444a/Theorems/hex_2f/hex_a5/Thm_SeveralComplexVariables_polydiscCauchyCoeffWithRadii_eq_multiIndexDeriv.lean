-- Prove2me | Theorems.hex_2f.hex_a5.Thm_SeveralComplexVariables_polydiscCauchyCoeffWithRadii_eq_multiIndexDeriv
-- name    : SeveralComplexVariables.polydiscCauchyCoeffWithRadii_eq_multiIndexDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:58.96525+00:00
-- url     : https://prove2.me/theorems/2fa53039-24c1-572b-b89f-2b5bc11d1082
-- title:
--   Several Complex Variables: polydisc Cauchy Coeff With Radii eq multi Index Deriv
-- statement:
--   Cauchy coefficients are the mixed Taylor coefficients, independent of a contour choice.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L281-L290
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L281-L290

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

theorem SeveralComplexVariables.polydiscCauchyCoeffWithRadii_eq_multiIndexDeriv {f : (Fin d → ℂ) → E}
    {c : Fin d → ℂ} {R : Fin d → ℝ} (hR : ∀ i, 0 < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i)) (m : Fin d → ℕ) :
    polydiscCauchyCoeffWithRadii f c R m =
      (∏ i, (m i).factorial : ℂ)⁻¹ • multiIndexDeriv m f c := by sorry
