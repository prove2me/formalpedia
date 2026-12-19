-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.weighted_ddd_peak_functional
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:55:46.04514+00:00
-- url     : https://prove2.me/submissions/a729cc0e-c7c1-4f64-986b-7e62f63387b5

import Definitions.hex_b2.hex_0d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_WeightedDddFields
import Definitions.hex_73.hex_09.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakMixture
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
import Theorems.hex_7f.hex_3c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_weighted_ddd_coefficient
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Each original capped/capped/plain scalar is affine in the SAME length and multiplier data. -/
private theorem weighted_ddd_peak_scalar {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (n d : ι → Fin 3 → ℝ) (E : ι → Fin 4 → ℝ) (bar xyz : Fin 3 → ℝ) (t L beta : ℝ)
    (hw : (∑ v,w v)=1) (hn : ∀ j,(∑ v,w v*n v j)=bar j)
    (i : Fin 3) (j : Fin 4) (y : ℝ) :
    (∑ v,w v*dddPeakScalar (n v) xyz (d v) (E v) t L beta i j y)=
      dddPeakScalar bar xyz (fun i => ∑ v,w v*d v i) (fun j => ∑ v,w v*E v j) t L beta i j y := by
  have hc := weighted_ddd_coefficient w n bar xyz L hw hn j i
  have hd : (∑ v,w v*(t*d v i+1/10))=t*(∑ v,w v*d v i)+1/10 := by
    simp only [mul_add,Finset.sum_add_distrib]
    rw [← Finset.sum_mul,hw,one_mul,Finset.mul_sum]
    apply congrArg (fun z : ℝ => z+1/10)
    apply Finset.sum_congr rfl
    intro v _
    ring
  dsimp only [dddPeakScalar]
  calc
    _ = (∑ v,w v*dddCoefficient (n v) xyz L j i)*y^t-
        (if j=0 then L else 2-L)*(∑ v,w v*(t*d v i+1/10))*y+
        (∑ v,w v*E v j)*(if i=2 then beta*y^(1+t) else min 1 (y^(1+t))) := by
      simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = _ := by rw [hc,hd]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The full original peak score, all12children and ALL three distinct multipliers use the SAME weights. -/
theorem _root_.solution {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (n d : ι → Fin 3 → ℝ) (E : ι → Fin 4 → ℝ) (bar xyz : Fin 3 → ℝ)
    (fee : ι → ℝ) (t L beta : ℝ) (y : Fin 3 → Fin 4 → ℝ)
    (hw : (∑ v,w v)=1) (hn : ∀ j,(∑ v,w v*n v j)=bar j) :
    (∑ v,w v*dddPeakFunctional (n v) xyz (d v) (E v) t L beta (fee v) y)=
      dddPeakFunctional bar xyz (fun i => ∑ v,w v*d v i) (fun j => ∑ v,w v*E v j)
        t L beta (∑ v,w v*fee v) y := by
  have hd (i : Fin 3) : (∑ v,w v*(2*(t*d v i+1/10)))=2*(t*(∑ v,w v*d v i)+1/10) := by
    calc
      _ = 2*t*(∑ v,w v*d v i)+(2/10)*(∑ v,w v) := by
        simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = _ := by rw [hw];ring
  have hsum {κ : Type} [Fintype κ] (A : ι → ℝ) (B : ι → κ → ℝ) :
      (∑ v,w v*(A v+∑ j,B v j))=(∑ v,w v*A v)+∑ j,∑ v,w v*B v j := by
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    rw [Finset.sum_comm]
  have hi (i : Fin 3) :
      (∑ v,w v*(2*(t*d v i+1/10)+∑ j : Fin 4,dddPeakScalar (n v) xyz (d v) (E v) t L beta i j (y i j)))=
      2*(t*(∑ v,w v*d v i)+1/10)+∑ j : Fin 4,
        dddPeakScalar bar xyz (fun i => ∑ v,w v*d v i) (fun j => ∑ v,w v*E v j) t L beta i j (y i j) := by
    rw [hsum (fun v => 2*(t*d v i+1/10))
      (fun v (j : Fin 4) => dddPeakScalar (n v) xyz (d v) (E v) t L beta i j (y i j)),hd]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact weighted_ddd_peak_scalar w n d E bar xyz t L beta hw hn i j (y i j)
  change (∑ v,w v*(fee v+∑ i : Fin 3,_))=(∑ v,w v*fee v)+∑ i : Fin 3,_
  rw [hsum fee (fun v (i : Fin 3) => 2*(t*d v i+1/10)+∑ j : Fin 4,
    dddPeakScalar (n v) xyz (d v) (E v) t L beta i j (y i j))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact hi i
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
