-- Prove2me | solution 1 for Chemotaxis.Paper2.intervalConjugateDuhamel_secondDeriv_intervalIntegrable_Icc_of_late_deriv_holder
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:45:05.428633+00:00
-- url     : https://prove2.me/submissions/31c37a9e-d018-4fed-be17-5ef55ef44ceb

import Definitions.hex_c3.hex_59.Def_Chemotaxis_Paper2_IntervalConjugateDuhamelSpatialC2
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open MeasureTheory Filter
open scoped Topology
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure intervalSet)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator weightedHeatHessConst)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1

theorem solution
    {t theta CQ CQd HQd : ℝ} (ht : 0 < t)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hCQ : 0 ≤ CQ) (hHQd : 0 ≤ HQd)
    {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    (hF_bound : ∀ s y, |F s y| ≤ CQ)
    (hF_cont : ∀ s ∈ Set.Ioo (0 : ℝ) t, Continuous (F s))
    (hF_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (F s) (deriv (F s) z) z)
    (hF_deriv_int : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      IntervalIntegrable (deriv (F s)) volume 0 1)
    (hF0 : ∀ s, F s 0 = 0) (hF1 : ∀ s, F s 1 = 0)
    (hF_deriv_bound : ∀ s, t / 2 < s → s < t →
      ∀ z, |deriv (F s) z| ≤ CQd)
    (hF_deriv_holder : ∀ s, t / 2 < s → s < t →
      ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        |deriv (F s) a - deriv (F s) b| ≤ HQd * |a - b| ^ theta)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable
      (fun s ↦ deriv (fun y ↦ deriv
        (fun z ↦ intervalConjugateKernelOperator (t - s) (F s) z) y) x)
      volume 0 t := by
  set Cmix : ℝ := 5 * Real.sqrt 2 / 2 with hCmix
  set Cgrad : ℝ :=
    Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant with hCgrad
  set Cearly : ℝ := Cmix * (t / 4) ^ (-(1 : ℝ)) *
    (Cgrad * (t / 4) ^ (-(1 / 2) : ℝ) * CQ) with hCearly
  set Clate : ℝ := weightedHeatHessConst theta * HQd with hClate
  set bound : ℝ → ℝ := fun s ↦
    Cearly + Clate * (t - s) ^ (-1 + theta / 2 : ℝ) with hbound
  have ht4 : 0 < t / 4 := by positivity
  have hCmix_nn : 0 ≤ Cmix := by rw [hCmix]; positivity
  have hCgrad_nn : 0 ≤ Cgrad := by
    rw [hCgrad]
    exact Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant_nonneg
  have hCearly_nn : 0 ≤ Cearly := by
    rw [hCearly]
    exact mul_nonneg
      (mul_nonneg hCmix_nn (Real.rpow_nonneg ht4.le _))
      (mul_nonneg (mul_nonneg hCgrad_nn (Real.rpow_nonneg ht4.le _)) hCQ)
  have hClate_nn : 0 ≤ Clate := by
    rw [hClate]
    exact mul_nonneg
      (Chemotaxis.IntervalNeumannFullKernel.weightedHeatHessConst_nonneg theta) hHQd
  have hbound_int : IntervalIntegrable bound volume 0 t := by
    rw [hbound]
    have hc : IntervalIntegrable (fun _ : ℝ ↦ Cearly) volume 0 t :=
      intervalIntegrable_const
    exact hc.add
      ((Chemotaxis.IntervalNeumannFullKernel.intervalIntegrable_sub_rpow_hessian
        (t := t) htheta0).const_mul Clate)
  have hsecond : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      DifferentiableAt ℝ
        (fun y ↦ deriv
          (fun z ↦ intervalConjugateKernelOperator (t - s) (F s) z) y) x := by
    intro s hs
    have hlag : 0 < t - s := sub_pos.mpr hs.2
    rcases le_or_gt s (t / 2) with hearly | hlate
    · exact intervalConjugateKernelOperator_hasDerivAt_deriv_of_split_Icc
        hlag (hF_cont s hs) (hF_int s) (hF_bound s) hx
    · exact (intervalConjugateKernelOperator_hasDerivAt_deriv_of_deriv
        hlag (hF_cont s hs).continuousOn (hF_deriv s hs)
          (hF_deriv_int s hs) (hF0 s) (hF1 s)
          (measurable_deriv (F s)).aestronglyMeasurable
          (hF_deriv_bound s hlate hs.2) x).differentiableAt
  have hmeas : AEStronglyMeasurable
      (fun s ↦ deriv (fun y ↦ deriv
        (fun z ↦ intervalConjugateKernelOperator (t - s) (F s) z) y) x)
      (volume.restrict (Set.uIoc (0 : ℝ) t)) :=
    intervalConjugateKernelOperator_s_dependent_secondDeriv_aestronglyMeasurable_x
      ht hF_meas hF_int hF_bound hsecond
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_eq_eq_singleton]
    exact Real.volume_singleton
  have hpoint : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      |deriv (fun y ↦ deriv
        (fun z ↦ intervalConjugateKernelOperator (t - s) (F s) z) y) x| ≤
        bound s := by
    intro s hs
    have hlag : 0 < t - s := sub_pos.mpr hs.2
    rcases le_or_gt s (t / 2) with hearly | hlate
    · have hhalf_ge : t / 4 ≤ (t - s) / 2 := by linarith
      have hp1 : ((t - s) / 2) ^ (-(1 : ℝ)) ≤
          (t / 4) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ht4 hhalf_ge (by norm_num)
      have hp2 : ((t - s) / 2) ^ (-(1 / 2) : ℝ) ≤
          (t / 4) ^ (-(1 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos ht4 hhalf_ge (by norm_num)
      have hraw := intervalConjugateKernelOperator_secondDeriv_abs_le_of_split_Icc
        hlag (hF_cont s hs) (hF_int s) (hF_bound s) hx
      have hinner :
          Cgrad * ((t - s) / 2) ^ (-(1 / 2) : ℝ) * CQ ≤
            Cgrad * (t / 4) ^ (-(1 / 2) : ℝ) * CQ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp2 hCgrad_nn) hCQ
      have hearly_bound : |deriv (fun y ↦ deriv
          (fun z ↦ intervalConjugateKernelOperator (t - s) (F s) z) y) x| ≤
          Cearly := by
        refine hraw.trans ?_
        rw [hCearly, hCmix, hCgrad]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hp1 hCmix_nn) hinner
          (mul_nonneg (mul_nonneg hCgrad_nn
            (Real.rpow_nonneg (by linarith : 0 ≤ (t - s) / 2) _)) hCQ)
          (mul_nonneg hCmix_nn (Real.rpow_nonneg ht4.le _))
      rw [hbound]
      exact hearly_bound.trans (le_add_of_nonneg_right
        (mul_nonneg hClate_nn (Real.rpow_nonneg hlag.le _)))
    · have hraw :=
        intervalConjugateKernelOperator_secondDeriv_abs_le_of_deriv_holder_Icc
          hlag htheta0 htheta1 (hF_cont s hs).continuousOn
            (hF_deriv s hs) (hF_deriv_int s hs) (hF0 s) (hF1 s)
            (measurable_deriv (F s)).aestronglyMeasurable
            (hF_deriv_bound s hlate hs.2) hHQd
            (hF_deriv_holder s hlate hs.2) hx
      have hlate_bound : |deriv (fun y ↦ deriv
          (fun z ↦ intervalConjugateKernelOperator (t - s) (F s) z) y) x| ≤
          Clate * (t - s) ^ (-1 + theta / 2 : ℝ) := by
        rw [hClate]
        convert hraw using 1; ring
      rw [hbound]
      exact hlate_bound.trans (le_add_of_nonneg_left hCearly_nn)
  have hdom_ae : ∀ᵐ s ∂(volume.restrict (Set.uIoc (0 : ℝ) t)),
      ‖deriv (fun y ↦ deriv
        (fun z ↦ intervalConjugateKernelOperator (t - s) (F s) z) y) x‖ ≤
        bound s := by
    rw [Set.uIoc_of_le ht.le, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hne] with s hst hs
    rw [Real.norm_eq_abs]
    exact hpoint s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
  rw [intervalIntegrable_iff] at hbound_int ⊢
  exact Integrable.mono' hbound_int hmeas hdom_ae
