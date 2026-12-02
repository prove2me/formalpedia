-- Prove2me | Theorems.hex_19.hex_8d.Thm_UnitaryProducts_PaperProof_Spin_step_phase_axis_eventually
-- name    : UnitaryProducts.PaperProof.Spin.step_phase_axis_eventually
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:27:52.176168+00:00
-- url     : https://prove2.me/theorems/198da700-0602-5d74-9f5a-65656b2e1948
-- title:
--   Spin: step phase axis eventually
-- statement:
--   For each fixed precession angle, the exact normal form applies at all
--   sufficiently large runtimes; positivity of the step cosine is automatic.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L155-L164
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L155-L164

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter Asymptotics Complex Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.PaperProof.Spin.step_phase_axis_eventually {ω : ℝ} (hω : 0 < ω) (hω2 : ω < 2 * π) (θ : ℝ) :
    ∀ᶠ T : ℕ in atTop, step ω (θ / (2 * T)) =
      evol (angleAxis (stepAngle ω (θ / (2 * T)))) (stepPhase ω (θ / (2 * T))) := by sorry
