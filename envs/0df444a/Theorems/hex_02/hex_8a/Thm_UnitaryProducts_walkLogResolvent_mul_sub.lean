-- Prove2me | Theorems.hex_02.hex_8a.Thm_UnitaryProducts_walkLogResolvent_mul_sub
-- name    : UnitaryProducts.walkLogResolvent_mul_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:46.536223+00:00
-- url     : https://prove2.me/theorems/028a62eb-4040-5a61-a3e5-009bbd78f7c3
-- title:
--   Unitary Products: walk Log Resolvent mul sub
-- statement:
--   Lemma A.2: the division-free resolvent identity, valid also at `u = 0`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L115-L123
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L115-L123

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
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
omit [CompleteSpace A]

theorem UnitaryProducts.walkLogResolvent_mul_sub (V : A) (u : ℝ)
    (hu : IsUnit (1 + u • (V - 1))) :
    u • ((V - 1) * walkLogResolvent V u) = 1 - walkLogResolvent V u := by sorry
