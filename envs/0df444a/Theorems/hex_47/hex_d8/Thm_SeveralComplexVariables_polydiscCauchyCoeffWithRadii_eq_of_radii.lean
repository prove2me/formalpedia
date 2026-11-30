-- Prove2me | Theorems.hex_47.hex_d8.Thm_SeveralComplexVariables_polydiscCauchyCoeffWithRadii_eq_of_radii
-- name    : SeveralComplexVariables.polydiscCauchyCoeffWithRadii_eq_of_radii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:17:54.229496+00:00
-- url     : https://prove2.me/theorems/47d8709d-f46b-5a4a-8515-f5b4e273fbf0
-- title:
--   Several Complex Variables: polydisc Cauchy Coeff With Radii eq of radii
-- statement:
--   Changing the positive contour radii does not change the Cauchy coefficients.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L302-L312
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L302-L312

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

theorem SeveralComplexVariables.polydiscCauchyCoeffWithRadii_eq_of_radii {f : (Fin d → ℂ) → E}
    {c : Fin d → ℂ} {R S : Fin d → ℝ} (hR : ∀ i, 0 < R i) (hS : ∀ i, 0 < S i)
    (hfcR : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfaR : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i))
    (hfcS : ContinuousOn f (closedPolydiscWithRadii c S))
    (hfaS : ∀ z ∈ closedPolydiscWithRadii c S, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i)) (m : Fin d → ℕ) :
    polydiscCauchyCoeffWithRadii f c R m = polydiscCauchyCoeffWithRadii f c S m := by sorry
