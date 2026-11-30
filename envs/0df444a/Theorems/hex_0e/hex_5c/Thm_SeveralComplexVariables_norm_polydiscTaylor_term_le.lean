-- Prove2me | Theorems.hex_0e.hex_5c.Thm_SeveralComplexVariables_norm_polydiscTaylor_term_le
-- name    : SeveralComplexVariables.norm_polydiscTaylor_term_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:19:10.940108+00:00
-- url     : https://prove2.me/theorems/0e5c0cfb-9525-5f9b-b345-b8bfdcd12ca8
-- title:
--   Several Complex Variables: norm polydisc Taylor term le
-- statement:
--   A summable geometric majorant for individual Taylor terms on a smaller closed polydisc.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L164-L186
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L164-L186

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
omit [CompleteSpace E]

theorem SeveralComplexVariables.norm_polydiscTaylor_term_le {f : (Fin d → ℂ) → E} {c h : Fin d → ℂ}
    {R s : Fin d → ℝ} {M : ℝ} (hR : ∀ i, 0 < R i) (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ closedPolydiscWithRadii c R, ‖f z‖ ≤ M)
    (hh : ∀ i, ‖h i‖ ≤ s i) (m : Fin d → ℕ) :
    ‖(∏ i, h i ^ m i) • polydiscCauchyCoeffWithRadii f c R m‖ ≤
      M * ∏ i, (s i / R i) ^ m i := by sorry
