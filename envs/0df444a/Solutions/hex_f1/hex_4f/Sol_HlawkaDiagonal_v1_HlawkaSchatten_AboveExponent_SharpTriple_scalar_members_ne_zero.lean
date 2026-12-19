-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.scalar_members_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:56:25.172649+00:00
-- url     : https://prove2.me/submissions/cf5a2cee-74bc-4355-9f44-ecb054c517be

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_a6.hex_da.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_AllRow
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
import Theorems.hex_af.hex_06.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_rowForm_column_eq_zero
import Theorems.hex_fd.hex_0e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_rowForm_nonneg_of_cost_eq
import Theorems.hex_60.hex_e9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_rowForm_nonzero_members_of_zero
import Theorems.hex_2e.hex_62.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_column_nonzero
import Theorems.hex_cb.hex_4c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cost_bound_of_fin_three
import Theorems.hex_ae.hex_b4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_cost_fin_three
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- Every input entry and total entry of an actual sharp triple is nonzero. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (X : SharpTriple p) :
    (∀ i m : Fin 3, X.inputs i m ≠ 0) ∧
      ∀ m : Fin 3, stationarityTotal X.inputs m ≠ 0 := by
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  have hp1 : 1 < p := by linarith
  have hl := sharpReciprocal_pos_and_lt_one hp
  have hcost (a b c : Fin 4 → ℝ) : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c ≤
      (2 - sharpReciprocal p) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c +
        sharpReciprocal p * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (a + b + c) :=
    cost_bound_of_fin_three hp1 hl.1 hl.2 (sharpReciprocal_cost_fin_three hp1) a b c
  have hw : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X.inputs) := by
    rw [X.total_one]
    norm_num
  have hrow (r : Fin 3 → ℝ) : 0 ≤ rowForm p (sharpReciprocal p) X.inputs r :=
    rowForm_nonneg_of_cost_eq hp2 hcost X.inputs X.cost_eq X.input_pos X.pair_pos hw r
  have hz (m : Fin 3) : rowForm p (sharpReciprocal p) X.inputs (fun i => X.inputs i m) = 0 :=
    rowForm_column_eq_zero hp2 hcost X.inputs X.cost_eq X.input_pos X.pair_pos hw m
  have hr (m : Fin 3) : (fun i => X.inputs i m) ≠ 0 := by
    obtain ⟨i, hi⟩ := SharpTriple.column_nonzero hp X m
    intro h
    exact hi (congrFun h i)
  have hm (m : Fin 3) : (∀ i : Fin 3, X.inputs i m ≠ 0) ∧
      scalarTotal (fun i => X.inputs i m) ≠ 0 :=
    rowForm_nonzero_members_of_zero hp2 hl.1 (by linarith [hl.2]) X.inputs
      X.input_pos X.pair_pos hw hrow (fun i => X.inputs i m) (hz m) (hr m)
  refine ⟨fun i m => (hm m).1 i, ?_⟩
  intro m
  simpa [scalarTotal, stationarityTotal] using (hm m).2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
