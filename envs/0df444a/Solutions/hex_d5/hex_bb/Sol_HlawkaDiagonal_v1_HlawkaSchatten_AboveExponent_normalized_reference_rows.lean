-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.normalized_reference_rows
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:19:28.052895+00:00
-- url     : https://prove2.me/submissions/bcf6b607-767e-42e5-9a30-0e4bbe4d076b

import Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
import Definitions.hex_89.hex_6e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_ReferenceData
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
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
import Theorems.hex_e7.hex_1d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normalized_reference_a

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.SourceTemplate Set
private theorem normalized_reference_scale {p tau mu : ℝ} (ht0 : 0 < tau) (ht2 : tau < 2) :
    (normalizedModel p tau mu).nStar*(normalizedModel p tau mu).u = cyclicReferenceScale p tau := by
  have hu : 0 < (2+tau^p)^(-1/p) := Real.rpow_pos_of_pos (by positivity) _
  have hroot : 0 < (3 : ℝ)^(1/p) := Real.rpow_pos_of_pos (by norm_num) _
  have ha := normalized_reference_a p tau mu
  change (3 : ℝ)^(-1/p) = 1/(3 : ℝ)^(1/p) at ha
  change ((3 : ℝ)^(-1/p)/((2-tau)*(2+tau^p)^(-1/p)))*(2+tau^p)^(-1/p) =
    1/((3 : ℝ)^(1/p)*(2-tau))
  rw [ha]
  field_simp [hu.ne', hroot.ne', (sub_pos.mpr ht2).ne']
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.SourceTemplate Set
theorem _root_.solution {p tau mu : ℝ} (ht0 : 0 < tau) (ht2 : tau < 2) (i : Fin 3) :
    (normalizedModel p tau mu).nStar •
      projectionStar (normalizedModel p tau mu).u (normalizedModel p tau mu).d i =
        cyclicReference p tau i := by
  have hs := normalized_reference_scale (p := p) (mu := mu) ht0 ht2
  ext m
  change (normalizedModel p tau mu).nStar*
    (if m=i then -(normalizedModel p tau mu).d else (normalizedModel p tau mu).u) =
      cyclicReferenceScale p tau*(if i=m then -tau else 1)
  by_cases hm : m=i
  · rw [if_pos hm, if_pos hm.symm]
    change (normalizedModel p tau mu).nStar*(-(tau*(normalizedModel p tau mu).u)) = _
    calc
      _ = -tau*((normalizedModel p tau mu).nStar*(normalizedModel p tau mu).u) := by ring
      _ = _ := by rw [hs]; ring
  · rw [if_neg hm, if_neg (Ne.symm hm), mul_one]
    exact hs
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
