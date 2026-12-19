-- Prove2me | Theorems.hex_0c.hex_b3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_lpNorm_finTwo_eq_integral
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.lpNorm_finTwo_eq_integral
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T22:19:39.364182+00:00
-- url     : https://prove2.me/theorems/0cb39dda-992d-5d69-878e-3c22f739d011
-- title:
--   lpNorm_finTwo_eq_integral
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.lpNorm_finTwo_eq_integral.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Reduction/PlaneRepresentation.lean; Git blob f368889bfee33174b80611eadad72c910e613429; source SHA-256 a0f09dfa7c0a385a4f7b415310ee2d99648042300ff5d6149abf2327854d413b; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_44.hex_6d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_PlaneKernel
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_5a.hex_93.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_hasDerivAt_planePhi
import Theorems.hex_d0.hex_ab.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_hasDerivAt_planeSlope
import Theorems.hex_47.hex_8b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_integrable_planeDensity_abs
import Theorems.hex_66.hex_e0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tendsto_planePhi_sub_mul_planeSlope_atTop
import Theorems.hex_43.hex_56.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tendsto_planeSlope_atTop
import Theorems.hex_10.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_smul
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory Set Filter
open scoped Topology
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.lpNorm_finTwo_eq_integral {p : ℝ} (hp : 2 < p) (x y : ℝ) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (![x, y] : Fin 2 → ℝ) =
      ∫ t : ℝ, |x - t * y| * planeDensity p t := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
