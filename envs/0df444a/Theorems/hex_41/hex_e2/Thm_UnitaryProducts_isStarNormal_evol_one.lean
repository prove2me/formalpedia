-- Prove2me | Theorems.hex_41.hex_e2.Thm_UnitaryProducts_isStarNormal_evol_one
-- name    : UnitaryProducts.isStarNormal_evol_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:18:48.826153+00:00
-- url     : https://prove2.me/theorems/41e2db39-e4ee-5575-9bd8-1ae7b5c8e324
-- title:
--   Unitary Products: is Star Normal evol one
-- statement:
--   $e^{-iH}$ is normal for Hermitian $H$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L449-L451
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L449-L451

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.isStarNormal_evol_one {H : 𝕄} (hH : H.IsHermitian) : IsStarNormal (evol H 1) := by sorry
