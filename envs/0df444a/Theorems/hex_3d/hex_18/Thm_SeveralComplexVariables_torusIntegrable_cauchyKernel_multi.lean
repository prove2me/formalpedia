-- Prove2me | Theorems.hex_3d.hex_18.Thm_SeveralComplexVariables_torusIntegrable_cauchyKernel_multi
-- name    : SeveralComplexVariables.torusIntegrable_cauchyKernel_multi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:19:47.57921+00:00
-- url     : https://prove2.me/theorems/3d18b47e-8fd3-4c3e-9d72-a13dd7faca59
-- title:
--   Several Complex Variables: torus Integrable cauchy Kernel multi
-- statement:
--   Every higher Cauchy kernel times a continuous function is integrable on its contour.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L83-L101
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L83-L101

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

theorem SeveralComplexVariables.torusIntegrable_cauchyKernel_multi {f : (Fin d → ℂ) → E}
    {c w : Fin d → ℂ} {R : Fin d → ℝ} (hR : ∀ i, 0 < R i)
    (hw : w ∈ polydiscWithRadii c R)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R)) (m : Fin d → ℕ) :
    TorusIntegrable (fun z => cauchyKernel m w z • f z) c R := by sorry
