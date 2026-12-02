-- Prove2me | Theorems.hex_46.hex_e1.Thm_UnitaryProducts_hasDerivAt_integral_compact_rectangle
-- name    : UnitaryProducts.hasDerivAt_integral_compact_rectangle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:00.742971+00:00
-- url     : https://prove2.me/theorems/46e15b88-f875-5bd6-b623-2036e053b30a
-- title:
--   Unitary Products: has Deriv At integral compact rectangle
-- statement:
--   Differentiation on a compact rectangle supplies its own uniform majorant.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L496-L527
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L496-L527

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
open MeasureTheory Filter
open scoped Topology
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
omit [CompleteSpace A]

theorem UnitaryProducts.hasDerivAt_integral_compact_rectangle {F F' : ℝ → ℝ → A} {a b s : ℝ}
    (hs : s ∈ Ioo a b)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hF' : ContinuousOn (Function.uncurry F') (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hd : ∀ x ∈ Ioo a b, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ F y t) (F' x t) x) :
    HasDerivAt (fun x ↦ ∫ t : ℝ in (0 : ℝ)..1, F x t)
      (∫ t : ℝ in (0 : ℝ)..1, F' s t) s := by sorry
