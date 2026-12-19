-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.low_vertex_primal_strict
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:21:40.741868+00:00
-- url     : https://prove2.me/submissions/bde305eb-d074-4501-bfce-f55cb7bc8090

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_64.hex_6f.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_LowActualExponent
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_62.hex_99.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowDIdentity
import Definitions.hex_6a.hex_3c.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFunctional
import Definitions.hex_95.hex_a9.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_Support
import Definitions.hex_53.hex_c2.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ActualTEndpointTransport
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_05.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnHeadCoordinates
import Definitions.hex_74.hex_5b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_LowAngularParameterPayment
import Definitions.hex_83.hex_1d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainActualArguments
import Definitions.hex_f3.hex_45.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainActualFeatures
import Definitions.hex_7e.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainLowActualTScore
import Definitions.hex_73.hex_1e.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainLowVertexPrimal
import Definitions.hex_7f.hex_3e.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainSupportAffine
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
import Theorems.hex_40.hex_74.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_check_sound
import Theorems.hex_4f.hex_61.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_real_d_multiplier_caps
import Theorems.hex_87.hex_c3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_low_actual_interpolated_support
import Theorems.hex_09.hex_4b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_low_d_functional_actual_identity
import Theorems.hex_4c.hex_96.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_low_t_score_le_canonical_endpoints
import Theorems.hex_f2.hex_74.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_low_two_d_parameter_excess_bound
import Theorems.hex_1f.hex_e3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_le_lowTrialLine
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow
/-- The common vertex primal is exactly both full D columns and the original actual T column. -/
private theorem SharpTriple.low_vertex_primal_columns {p : ℝ} (Y : SharpTriple p) (P : LowParameters) :
    Y.lowVertexPrimal P =
      mainDPrimal P p 0 ![Y.columnTotalRatio 0 0, Y.columnAbsRatio 0 0 0,
        Y.columnAbsRatio 0 0 1, Y.columnAbsRatio 0 0 2] +
      mainDPrimal P p 1 ![Y.columnTotalRatio 1 1, Y.columnAbsRatio 1 1 0,
        Y.columnAbsRatio 1 1 1, Y.columnAbsRatio 1 1 2] +
      Y.tColumnActualScore 2 2 (fun j => (P.C j.castSucc 2 : ℝ))
        (fun j => (P.e j.castSucc : ℝ)) (P.C 3 2 : ℝ) := by
  unfold SharpTriple.lowVertexPrimal mainFeatureValue
  rw [Fintype.sum_prod_type]
  simp [SharpTriple.mainFeatures, SharpTriple.mainBonusFeatures, mainDPrimal,
    SharpTriple.tColumnActualScore, SharpTriple.tColumnThreeRatios,
    projectionNext, projectionPrev, Fin.sum_univ_three, Fin.sum_univ_four]
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow
/-- The two actual D corrections and original T projection pay the complete vertex primal. -/
private theorem SharpTriple.low_vertex_primal_le_endpoint_functionals {p : ℝ}
    (hp : criticalExponent < p) (hp3 : p ≤ 3) (Y : SharpTriple p)
    (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (P : LowParameters) (hP : P.Admissible)
    (htag : P.ProjectionContains (Y.columnAbsRatio 2 2 2 ^ (p - 1))) :
    Y.lowVertexPrimal P ≤
      max
        (P.functional (1 / (p - 1)) 0 (Y.lowActualArguments P 0))
        (P.functional (1 / (p - 1)) 1 (Y.lowActualArguments P 1)) +
      (lowTrialLine (1 / (p - 1)) - sharpReciprocal p) *
        (inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) - 1) := by
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have h0 := Y.low_d_functional_actual_identity hp P 0 (P.weights 0 : ℝ) (hw 0) hD0
  have h1 := Y.low_d_functional_actual_identity hp P 1 (P.weights 1 : ℝ) (hw 1) hD1
  have hTupper := Y.low_t_score_le_canonical_endpoints hp hp3 (hw 2) hT hhead P hP htag
  have hcaps := P.real_d_multiplier_caps hP hs
  have hpaid := Y.low_two_d_parameter_excess_bound hp hp3 (hw 0) (hw 1) hD0 hD1
    (sharpReciprocal_le_lowTrialLine hp hp3) hcaps.1 hcaps.2
  have hmax :
      max
        (P.functional (1 / (p - 1)) 0 (Y.lowActualArguments P 0))
        (P.functional (1 / (p - 1)) 1 (Y.lowActualArguments P 1)) =
      P.dFunctional (1 / (p - 1)) 0 (P.weights 0 : ℝ)
        (fourNatArguments (Y.mainDAngularArguments 0)) +
      P.dFunctional (1 / (p - 1)) 1 (P.weights 1 : ℝ)
        (fourNatArguments (Y.mainDAngularArguments 1)) +
      max
        (P.tFunctional (1 / (p - 1)) (P.endpoints 0)
          (threeNatArguments (Y.mainTAngularArguments (P.endpoints 0 : ℝ))))
        (P.tFunctional (1 / (p - 1)) (P.endpoints 1)
          (threeNatArguments (Y.mainTAngularArguments (P.endpoints 1 : ℝ)))) := by
    simp only [LowParameters.functional, SharpTriple.lowActualArguments]
    rw [max_add_add_left]
  rw [Y.low_vertex_primal_columns, hmax]
  linarith only [h0, h1, hTupper, hpaid]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow
/-- Both finite endpoint bounds give the full strict vertex bound with SAME actual input-sum payment. -/
theorem _root_.solution {p : ℝ}
    (hp : criticalExponent < p) (hp3 : p ≤ 3) (Y : SharpTriple p)
    (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (P : LowParameters) (R : Fin 2 → Checks.Support.Row)
    (hbind : ∀ k, P.check k.val (R k) = true) (hcheck : ∀ k, (R k).check = true)
    (htag : P.ProjectionContains (Y.columnAbsRatio 2 2 2 ^ (p - 1))) :
    Y.lowVertexPrimal P <
      (2 - lowTrialLine (1 / (p - 1))) * (∑ j : Fin 3, (P.point j : ℝ)) +
      lowTrialLine (1 / (p - 1)) + (∑ j : Fin 4, (P.e j : ℝ)) + (P.u : ℝ) +
      (lowTrialLine (1 / (p - 1)) - sharpReciprocal p) *
        (inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) - 1) := by
  have hP := (LowParameters.check_sound (hbind 0)).1
  have hu := Y.low_vertex_primal_le_endpoint_functionals hp hp3 hw hD0 hD1 hT hhead P hP htag
  have h0 := Y.low_actual_interpolated_support hp hp3 hw hD0 hD1 hT hhead P R hbind hcheck 0
  have h1 := Y.low_actual_interpolated_support hp hp3 hw hD0 hD1 hT hhead P R hbind hcheck 1
  exact hu.trans_lt (add_lt_add_of_lt_of_le (max_lt h0 h1) le_rfl)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
