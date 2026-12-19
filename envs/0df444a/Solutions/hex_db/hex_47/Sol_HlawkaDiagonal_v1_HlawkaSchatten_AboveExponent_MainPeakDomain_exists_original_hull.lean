-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.MainPeakDomain.exists_original_hull
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T05:04:44.59039+00:00
-- url     : https://prove2.me/submissions/88cb2fc5-ab82-4f2a-92ba-68baa18f1d7a

import Definitions.hex_21.hex_e6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakContract
import Definitions.hex_35.hex_f6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakPayloads
import Definitions.hex_06.hex_c5.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainPeakActualDomain
import Definitions.hex_b4.hex_1d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainPeakBoxes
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
import Theorems.hex_df.hex_df.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeakHulls_Cell000_hull
import Theorems.hex_9f.hex_b1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeakHulls_Cell001_hull
import Theorems.hex_c0.hex_b4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeakHulls_Cell002_hull
import Theorems.hex_39.hex_91.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeakHulls_Cell003_hull
import Theorems.hex_55.hex_28.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeakHulls_Cell004_hull
import Theorems.hex_5f.hex_f8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainPeakHulls_Cell005_hull
import Theorems.hex_42.hex_16.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_MainPeakDomain_exists_original_box
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open Checks.MainPeak
theorem _root_.solution {n : Fin 3 → ℝ} (h : MainPeakDomain n) :
    ∃ (c : Fin 6) (w : Fin (peakCellPayloads c).vertexCount → ℝ),
      (∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
      ∀ j,(∑ v,w v*(((peakCellPayloads c).parameters v).point j:ℝ))=n j := by
  obtain ⟨c,hc⟩ := h.exists_original_box
  have hpay (c : Fin 6) (hc : (mainPeakBoxes c).Contains (n 0) (n 1) (n 2)) :
      ∃ w : Fin (peakCellPayloads c).vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*(((peakCellPayloads c).parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j := by
    have ho := h.ordered
    fin_cases c
    · change ∃ w : Fin peakCellPayload000.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((peakCellPayload000.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainPeakBoxes,MainPeakBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainPeakHulls.Cell000.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin peakCellPayload001.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((peakCellPayload001.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainPeakBoxes,MainPeakBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainPeakHulls.Cell001.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin peakCellPayload002.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((peakCellPayload002.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainPeakBoxes,MainPeakBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainPeakHulls.Cell002.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin peakCellPayload003.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((peakCellPayload003.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainPeakBoxes,MainPeakBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainPeakHulls.Cell003.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin peakCellPayload004.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((peakCellPayload004.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainPeakBoxes,MainPeakBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainPeakHulls.Cell004.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho,ha0,ha1,hb0,hb1,hm0,hm1]
    · change ∃ w : Fin peakCellPayload005.vertexCount → ℝ,(∀ v,0 ≤ w v) ∧ (∑ v,w v)=1 ∧
        ∀ j,(∑ v,w v*((peakCellPayload005.parameters v).point j:ℝ))=
          (![n 0,n 1,n 2]:Fin 3 → ℝ) j
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainPeakBoxes,MainPeakBox.Contains] at hc
      rcases hc with ⟨ha0,ha1,hb0,hb1,hm0,hm1⟩
      apply Checks.MainPeakHulls.Cell005.hull (n 0) (n 1) (n 2) <;>
        linarith only [ho,ha0,ha1,hb0,hb1,hm0,hm1]
  obtain ⟨w,hw,hs,hn⟩ := hpay c hc
  refine ⟨c,w,hw,hs,?_⟩
  intro j
  have he : (![n 0,n 1,n 2]:Fin 3 → ℝ) j=n j := by fin_cases j <;> rfl
  exact (hn j).trans he
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
