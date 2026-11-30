-- Prove2me | Theorems.hex_3d.hex_7e.Thm_SeveralComplexVariables_norm_polydiscTaylor_remainder_le
-- name    : SeveralComplexVariables.norm_polydiscTaylor_remainder_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:20:23.714465+00:00
-- url     : https://prove2.me/theorems/3d7e5804-cfa9-4e2a-811f-999fb74f9ce6
-- title:
--   Several Complex Variables: norm polydisc Taylor remainder le
-- statement:
--   A uniform remainder bound for any finite Taylor polynomial. The right-hand side is
--   the tail of an explicitly summable product of geometric series.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L242-L266
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L242-L266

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

theorem SeveralComplexVariables.norm_polydiscTaylor_remainder_le {f : (Fin d → ℂ) → E} {c h : Fin d → ℂ}
    {R s : Fin d → ℝ} {M : ℝ} (hR : ∀ i, 0 < R i)
    (hs : ∀ i, 0 ≤ s i) (hsR : ∀ i, s i < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i))
    (hM : ∀ z ∈ closedPolydiscWithRadii c R, ‖f z‖ ≤ M)
    (hh : ∀ i, ‖h i‖ ≤ s i) (t : Finset (Fin d → ℕ)) :
    ‖f (c + h) - ∑ m ∈ t, (∏ i, h i ^ m i) • polydiscCauchyCoeffWithRadii f c R m‖ ≤
      ∑' m : {m : Fin d → ℕ // m ∉ t}, M * ∏ i, (s i / R i) ^ m.val i := by sorry
