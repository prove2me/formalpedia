-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainRestartedLpLinf.intervalConjugateKernelOperator_Lp_integral_le
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:47:41.839601+00:00
-- url     : https://prove2.me/submissions/3fb93c8f-0ed8-47ce-a5b6-ae1ab74feca5

import Definitions.hex_40.hex_64.Def_Chemotaxis_Paper2_IntervalBFormBNDualityCriterion
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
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
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Theorems.hex_84.hex_97.Thm_Chemotaxis_Paper2_IntervalDomainRestartedLpLinf_intervalConjugateKernelOperator_abs_rpow_le

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter
open scoped Topology Interval ENNReal
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.Paper2
open Chemotaxis.HeatKernelGradientEstimates

theorem solution
    {t r p : ℝ} (ht : 0 < t) (hrp : r.HolderConjugate p)
    {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (intervalMeasure 1)) :
    (∫ x, |intervalConjugateKernelOperator t f x| ^ p
        ∂ intervalMeasure 1) ≤
      (heatGradientLinftyLinftyConstant * t ^ (-(1 / 2 : ℝ))) ^ p *
        ∫ y, ‖f y‖ ^ p ∂ intervalMeasure 1 := by
  let mu := intervalMeasure 1
  let K : ℝ × ℝ → ℝ := fun z =>
    |intervalNeumannFullKernelDerivSeries t z.2 z.1|
  let F : ℝ × ℝ → ℝ := fun z => K z * ‖f z.2‖ ^ p
  let A : ℝ := heatGradientLinftyLinftyConstant * t ^ (-(1 / 2 : ℝ))
  have hA : 0 ≤ A := mul_nonneg heatGradientLinftyLinftyConstant_nonneg
    (Real.rpow_nonneg ht.le _)
  have hApos : 0 < A := by
    dsimp [A, heatGradientLinftyLinftyConstant]
    positivity
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le_of_gt hrp.symm.pos
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := by simp
  have hfp_int : Integrable (fun y => ‖f y‖ ^ p) mu := by
    simpa [mu, ENNReal.toReal_ofReal hrp.symm.nonneg] using
      hf.integrable_norm_rpow hp_ne_zero hp_ne_top
  have hK_meas : Measurable K := by
    dsimp [K]
    change Measurable (fun z : ℝ × ℝ =>
      ‖intervalNeumannFullKernelDerivSeries t z.2 z.1‖)
    exact (intervalNeumannFullKernelDerivSeries_joint_measurable.comp
      ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).norm
  have hF_meas : AEStronglyMeasurable F (mu.prod mu) := by
    dsimp [F]
    exact hK_meas.aestronglyMeasurable.mul
      hfp_int.aestronglyMeasurable.comp_snd
  have hF_int : Integrable F (mu.prod mu) := by
    refine (MeasureTheory.integrable_prod_iff' hF_meas).2 ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun y => ?_
      have hKsec : Integrable (fun x => K (x, y)) mu := by
        have hcont : ContinuousOn (fun x => K (x, y)) (Icc (0 : ℝ) 1) := by
          simpa [K, intervalNeumannFullKernelDerivSeries_eq_deriv_fst ht] using
            (continuousOn_deriv_intervalNeumannFullKernel_fst ht y).abs
        exact hcont.integrableOn_Icc
      exact hKsec.mul_const (‖f y‖ ^ p)
    · have hinner_meas : AEStronglyMeasurable
          (fun y => ∫ x, ‖F (x, y)‖ ∂mu) mu := by
        simpa only [Prod.swap_prod_mk] using
          hF_meas.norm.prod_swap.integral_prod_right'
      apply (hfp_int.const_mul A).mono hinner_meas
      refine Filter.Eventually.of_forall fun y => ?_
      have hKmass : (∫ x, K (x, y) ∂mu) ≤ A := by
        have hcv : (∫ x, K (x, y) ∂mu) =
            ∫ x in (0 : ℝ)..1,
              |deriv (fun z : ℝ => intervalNeumannFullKernel t z x) y| := by
          dsimp [K, mu]
          simp_rw [intervalNeumannFullKernelDerivSeries_eq_deriv_fst ht]
          simp only [intervalMeasure, intervalSet]
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        rw [hcv]
        exact intervalNeumannFullKernel_deriv_abs_interval_integral_le ht y
      have hKnonneg : ∀ x, 0 ≤ K (x, y) := fun x => abs_nonneg _
      calc
        ‖∫ x, ‖F (x, y)‖ ∂mu‖ =
            (∫ x, K (x, y) ∂mu) * ‖f y‖ ^ p := by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
            ← MeasureTheory.integral_mul_const]
          apply MeasureTheory.integral_congr_ae
          exact Filter.Eventually.of_forall fun x => by
            dsimp [F]
            rw [abs_of_nonneg]
            exact mul_nonneg (hKnonneg x)
              (Real.rpow_nonneg (abs_nonneg _) _)
        _ ≤ A * ‖f y‖ ^ p :=
          mul_le_mul_of_nonneg_right hKmass
            (Real.rpow_nonneg (norm_nonneg _) _)
        _ = ‖A * ‖f y‖ ^ p‖ := by
          rw [Real.norm_of_nonneg
            (mul_nonneg hA (Real.rpow_nonneg (norm_nonneg _) _))]
  have hright_int : Integrable
      (fun x => A ^ (p / r) * ∫ y, F (x, y) ∂mu) mu :=
    hF_int.integral_prod_left.const_mul (A ^ (p / r))
  have hfirst :
      (∫ x, |intervalConjugateKernelOperator t f x| ^ p ∂mu) ≤
        A ^ (p / r) * ∫ x, ∫ y, F (x, y) ∂mu ∂mu := by
    calc
      (∫ x, |intervalConjugateKernelOperator t f x| ^ p ∂mu) ≤
          ∫ x, A ^ (p / r) * ∫ y, F (x, y) ∂mu ∂mu := by
        apply MeasureTheory.integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun x =>
            Real.rpow_nonneg (abs_nonneg _) p
        · exact hright_int
        · exact Filter.Eventually.of_forall fun x => by
            have hx := intervalConjugateKernelOperator_abs_rpow_le
              ht hrp hf x
            have hrewrite :
                (∫ y,
                    |deriv (fun y' : ℝ => intervalNeumannFullKernel t x y') y| *
                      ‖f y‖ ^ p ∂mu) = ∫ y, F (x, y) ∂mu := by
              apply MeasureTheory.integral_congr_ae
              exact Filter.Eventually.of_forall fun y => by
                dsimp [F, K]
                rw [deriv_intervalNeumannFullKernel_snd_eq_fst_swap ht x y,
                  ← intervalNeumannFullKernelDerivSeries_eq_deriv_fst ht y x]
            rw [hrewrite] at hx
            simpa [A, mu] using hx
      _ = A ^ (p / r) * ∫ x, ∫ y, F (x, y) ∂mu ∂mu := by
        rw [MeasureTheory.integral_const_mul]
  have hswap :
      (∫ x, ∫ y, F (x, y) ∂mu ∂mu) =
        ∫ y, ∫ x, F (x, y) ∂mu ∂mu :=
    MeasureTheory.integral_integral_swap (μ := mu) (ν := mu)
      (f := fun x y => F (x, y)) hF_int
  have hsecond :
      (∫ y, ∫ x, F (x, y) ∂mu ∂mu) ≤
        A * ∫ y, ‖f y‖ ^ p ∂mu := by
    calc
      (∫ y, ∫ x, F (x, y) ∂mu ∂mu) ≤
          ∫ y, A * ‖f y‖ ^ p ∂mu := by
        apply MeasureTheory.integral_mono hF_int.integral_prod_right
          (hfp_int.const_mul A)
        intro y
        have hKmass : (∫ x, K (x, y) ∂mu) ≤ A := by
          have hcv : (∫ x, K (x, y) ∂mu) =
              ∫ x in (0 : ℝ)..1,
                |deriv (fun z : ℝ => intervalNeumannFullKernel t z x) y| := by
            dsimp [K, mu]
            simp_rw [intervalNeumannFullKernelDerivSeries_eq_deriv_fst ht]
            simp only [intervalMeasure, intervalSet]
            rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
              ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          rw [hcv]
          exact intervalNeumannFullKernel_deriv_abs_interval_integral_le ht y
        calc
          (∫ x, F (x, y) ∂mu) =
              (∫ x, K (x, y) ∂mu) * ‖f y‖ ^ p := by
            dsimp [F]
            rw [MeasureTheory.integral_mul_const]
          _ ≤ A * ‖f y‖ ^ p :=
            mul_le_mul_of_nonneg_right hKmass
              (Real.rpow_nonneg (norm_nonneg _) _)
      _ = A * ∫ y, ‖f y‖ ^ p ∂mu := by
        rw [MeasureTheory.integral_const_mul]
  have hexp : p / r + 1 = p := by
    have hsum := hrp.inv_add_inv_eq_one
    field_simp [hrp.ne_zero, hrp.symm.ne_zero] at hsum ⊢
    linarith
  calc
    (∫ x, |intervalConjugateKernelOperator t f x| ^ p ∂mu) ≤
        A ^ (p / r) * ∫ x, ∫ y, F (x, y) ∂mu ∂mu := hfirst
    _ = A ^ (p / r) * ∫ y, ∫ x, F (x, y) ∂mu ∂mu := by rw [hswap]
    _ ≤ A ^ (p / r) * (A * ∫ y, ‖f y‖ ^ p ∂mu) :=
      mul_le_mul_of_nonneg_left hsecond (Real.rpow_nonneg hA _)
    _ = A ^ p * ∫ y, ‖f y‖ ^ p ∂mu := by
      calc
        A ^ (p / r) * (A * ∫ y, ‖f y‖ ^ p ∂mu) =
            (A ^ (p / r) * A) * ∫ y, ‖f y‖ ^ p ∂mu := by ring
        _ = A ^ (p / r + 1) * ∫ y, ‖f y‖ ^ p ∂mu := by
          congr 1
          calc
            A ^ (p / r) * A = A ^ (p / r) * A ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = A ^ (p / r + 1) := (Real.rpow_add hApos _ _).symm
        _ = A ^ p * ∫ y, ‖f y‖ ^ p ∂mu := by rw [hexp]
    _ = (heatGradientLinftyLinftyConstant * t ^ (-(1 / 2 : ℝ))) ^ p *
        ∫ y, ‖f y‖ ^ p ∂ intervalMeasure 1 := rfl
