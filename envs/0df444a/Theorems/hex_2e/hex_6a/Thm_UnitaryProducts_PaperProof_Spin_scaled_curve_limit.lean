-- Prove2me | Theorems.hex_2e.hex_6a.Thm_UnitaryProducts_PaperProof_Spin_scaled_curve_limit
-- name    : UnitaryProducts.PaperProof.Spin.scaled_curve_limit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:18.692153+00:00
-- url     : https://prove2.me/theorems/2e6afdc8-8a4d-52c3-8651-26bffabf3c76
-- title:
--   Spin: scaled curve limit
-- statement:
--   A differentiable curve, sampled at θ/T and multiplied by T, converges
--   to θ times its derivative. This is the derivative expressed by Mathlib's
--   continuous divided slope, including θ = 0.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L282-L296
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L282-L296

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

theorem UnitaryProducts.PaperProof.Spin.scaled_curve_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} (hd : HasDerivAt f v 0) (θ : ℝ) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) • (f (θ / T) - f 0)) atTop (𝓝 (θ • v)) := by sorry
