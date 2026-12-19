-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.ddd_comparable_angular_nonneg_of_pairwise
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:59:57.989353+00:00
-- url     : https://prove2.me/submissions/a19eae0a-f1e9-422e-888a-7dd31425ce15

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_ce.hex_5b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_DDDActualRows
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
import Theorems.hex_a5.hex_3a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_ddd_comparable_angular_nonneg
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
/-- Select an actual minimum coefficient without permuting any input, head or angular row. -/
private theorem three_comparable_minimum_exists (d : Fin 3 → ℝ) (hd : ∀ i,0 ≤ d i)
    (hcomp : ∀ i j,2*d i ≤ 3*d j) :
    ∃ r : ℝ,0 ≤ r ∧ (∀ i,r ≤ d i) ∧ (∀ i,d i ≤ (3/2)*r) := by
  by_cases h01 : d 0 ≤ d 1
  · by_cases h02 : d 0 ≤ d 2
    · refine ⟨d 0,hd 0,?_,?_⟩
      · intro i
        fin_cases i
        · exact le_rfl
        · exact h01
        · exact h02
      · intro i
        linarith only [hcomp i 0]
    · have h20 : d 2 ≤ d 0 := (lt_of_not_ge h02).le
      refine ⟨d 2,hd 2,?_,?_⟩
      · intro i
        fin_cases i
        · exact h20
        · exact h20.trans h01
        · exact le_rfl
      · intro i
        linarith only [hcomp i 2]
  · have h10 : d 1 ≤ d 0 := (lt_of_not_ge h01).le
    by_cases h12 : d 1 ≤ d 2
    · refine ⟨d 1,hd 1,?_,?_⟩
      · intro i
        fin_cases i
        · exact h10
        · exact le_rfl
        · exact h12
      · intro i
        linarith only [hcomp i 1]
    · have h21 : d 2 ≤ d 1 := (lt_of_not_ge h12).le
      refine ⟨d 2,hd 2,?_,?_⟩
      · intro i
        fin_cases i
        · exact h21.trans h10
        · exact h21
        · exact le_rfl
      · intro i
        linarith only [hcomp i 2]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The SAME actual head vector and total row pay (P) from every original pairwise finite coefficient guard. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (d : Fin 3 → ℝ) (hd : ∀ i,0 ≤ d i) (hcomp : ∀ i j,2*d i ≤ 3*d j) :
    0 ≤ ∑ i,d i*(1-Y.dddPowerRows 0 i) := by
  obtain ⟨r,hr,hlo,hhi⟩ := three_comparable_minimum_exists d hd hcomp
  exact Y.ddd_comparable_angular_nonneg hp hw hD d hr hlo hhi
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
