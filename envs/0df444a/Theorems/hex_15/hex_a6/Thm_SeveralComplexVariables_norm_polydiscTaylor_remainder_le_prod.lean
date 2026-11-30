-- Prove2me | Theorems.hex_15.hex_a6.Thm_SeveralComplexVariables_norm_polydiscTaylor_remainder_le_prod
-- name    : SeveralComplexVariables.norm_polydiscTaylor_remainder_le_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:21:37.577337+00:00
-- url     : https://prove2.me/theorems/15a6a847-dbdf-47de-974e-3ed18bac0f59
-- title:
--   Several Complex Variables: norm polydisc Taylor remainder le prod
-- statement:
--   The geometric-tail bound written without an infinite sum: a finite polynomial is
--   subtracted from the product of the geometric sums.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L270-L290
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L270-L290

module
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Definitions.hex_29.hex_a0.Def_SeveralComplexVariables_PolydiscTaylor
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem SeveralComplexVariables.norm_polydiscTaylor_remainder_le_prod {f : (Fin d → ℂ) → E} {c h : Fin d → ℂ}
    {R s : Fin d → ℝ} {M : ℝ} (hR : ∀ i, 0 < R i)
    (hs : ∀ i, 0 ≤ s i) (hsR : ∀ i, s i < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i))
    (hM : ∀ z ∈ closedPolydiscWithRadii c R, ‖f z‖ ≤ M)
    (hh : ∀ i, ‖h i‖ ≤ s i) (t : Finset (Fin d → ℕ)) :
    ‖f (c + h) - ∑ m ∈ t, (∏ i, h i ^ m i) • polydiscCauchyCoeffWithRadii f c R m‖ ≤
      M * ((∏ i, (1 - s i / R i)⁻¹) - ∑ m ∈ t, ∏ i, (s i / R i) ^ m i) := by sorry
