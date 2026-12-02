-- Prove2me | Theorems.hex_43.hex_bd.Thm_UnitaryProducts_PaperProof_Spin_step_phase_uniform
-- name    : UnitaryProducts.PaperProof.Spin.step_phase_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:48:50.061973+00:00
-- url     : https://prove2.me/theorems/43bddcf1-52d4-5992-ab4f-25428507e4cd
-- title:
--   Spin: step phase uniform
-- statement:
--   The phase estimate written with the paper's parameters: one constant
--   bounds ξ−ω/2 by θ²/T² for every positive integer runtime.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L82-L101
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L82-L101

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

theorem UnitaryProducts.PaperProof.Spin.step_phase_uniform {ω : ℝ} (hω : 0 < ω) (hω2 : ω < 2 * π) :
    ∃ C > 0, ∃ δ > 0, ∀ θ : ℝ, |θ| < δ → ∀ T : ℕ, 0 < T →
      |stepPhase ω (θ / (2 * T)) - ω / 2| ≤ C * θ ^ 2 / (T : ℝ) ^ 2 := by sorry
