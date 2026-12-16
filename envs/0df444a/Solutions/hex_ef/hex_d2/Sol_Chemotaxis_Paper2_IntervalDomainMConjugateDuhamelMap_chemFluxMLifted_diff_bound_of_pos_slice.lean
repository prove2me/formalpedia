-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap.chemFluxMLifted_diff_bound_of_pos_slice
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:08:22.473031+00:00
-- url     : https://prove2.me/submissions/c573224b-6418-4aec-b441-c57813d6532c

import Definitions.hex_29.hex_d0.Def_Chemotaxis_Paper2_IntervalDomainMConjugateDuhamelMap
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
import Mathlib.Analysis.Normed.Group.Tannery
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
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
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

open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.Paper2
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz
open Chemotaxis.IntervalResolverWeakBounds
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params) {c M d : ℝ}
    (hc : 0 < c) (hcM : c ≤ M) (hd_nn : 0 ≤ d)
    {u w : intervalDomainPoint → ℝ}
    (hu_bound : ∀ x, |u x| ≤ M) (hu_floor : ∀ x, c ≤ u x)
    (hu_cont : Continuous u)
    (hw_bound : ∀ x, |w x| ≤ M) (hw_floor : ∀ x, c ≤ w x)
    (hw_cont : Continuous w)
    (hd : ∀ x, |u x - w x| ≤ d) (y : ℝ) :
    |chemFluxMLifted p u y - chemFluxMLifted p w y| ≤
      (powerLip p.m c M *
          (Real.sqrt (∑' k : ℕ,
            (intervalNeumannResolverGradWeight p k) ^ 2) *
              (2 * (p.ν * M ^ p.γ))) +
        M ^ p.m *
          (Real.sqrt (∑' k : ℕ,
            (intervalNeumannResolverGradWeight p k) ^ 2) *
              (2 * (p.ν * powerLip p.γ c M))) +
        M ^ p.m *
          (Real.sqrt (∑' k : ℕ,
            (intervalNeumannResolverGradWeight p k) ^ 2) *
              (2 * (p.ν * M ^ p.γ))) * p.β *
          (Real.sqrt (∑' k : ℕ,
            (intervalNeumannResolverWeight p k) ^ 2) *
              (2 * (p.ν * powerLip p.γ c M)))) * d := by
  let BG := Real.sqrt (∑' k : ℕ,
      (intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ))
  let LG := Real.sqrt (∑' k : ℕ,
      (intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * powerLip p.γ c M))
  let LR := Real.sqrt (∑' k : ℕ,
      (intervalNeumannResolverWeight p k) ^ 2) *
        (2 * (p.ν * powerLip p.γ c M))
  let LA := powerLip p.m c M
  have hM : 0 < M := hc.trans_le hcM
  have hLA : 0 ≤ LA := powerLip_nonneg p.hm hc hcM
  have hLγ : 0 ≤ powerLip p.γ c M := powerLip_nonneg p.hγ hc hcM
  have hBG : 0 ≤ BG := by
    dsimp [BG]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM.le _)))
  have hLG : 0 ≤ LG := by
    dsimp [LG]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg p.hν.le hLγ))
  have hLR : 0 ≤ LR := by
    dsimp [LR]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg p.hν.le hLγ))
  unfold chemFluxMLifted
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · have hcont_u : ContinuousOn (intervalDomainLift u) (Set.Icc (0 : ℝ) 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : Set.domRestrict (Set.Icc (0 : ℝ) 1) (intervalDomainLift u) = u := by
        ext ⟨x, hx⟩
        simp [Set.domRestrict, intervalDomainLift, hx]
      rw [heq]
      exact hu_cont
    have hcont_w : ContinuousOn (intervalDomainLift w) (Set.Icc (0 : ℝ) 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : Set.domRestrict (Set.Icc (0 : ℝ) 1) (intervalDomainLift w) = w := by
        ext ⟨x, hx⟩
        simp [Set.domRestrict, intervalDomainLift, hx]
      rw [heq]
      exact hw_cont
    have hmem_u : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        intervalDomainLift u x ∈ Set.Icc c M := by
      intro x hx
      exact ⟨by simpa [intervalDomainLift, hx] using hu_floor ⟨x, hx⟩,
        by simpa [intervalDomainLift, hx] using (abs_le.mp (hu_bound ⟨x, hx⟩)).2⟩
    have hmem_w : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        intervalDomainLift w x ∈ Set.Icc c M := by
      intro x hx
      exact ⟨by simpa [intervalDomainLift, hx] using hw_floor ⟨x, hx⟩,
        by simpa [intervalDomainLift, hx] using (abs_le.mp (hw_bound ⟨x, hx⟩)).2⟩
    have hlift : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |intervalDomainLift u x - intervalDomainLift w x| ≤ d := by
      intro x hx
      simpa [intervalDomainLift, hx] using hd ⟨x, hx⟩
    have hpow := rpow_lipschitz_on_pos_Icc p.hm hc (hmem_u y hy) (hmem_w y hy)
    have had : |intervalDomainLift u y ^ p.m - intervalDomainLift w y ^ p.m| ≤
        LA * d := hpow.trans (mul_le_mul_of_nonneg_left (hlift y hy) hLA)
    have hgradU : |resolverGradReal p u y| ≤ BG := by
      exact resolverGrad_sup_le_of_bounded p hcont_u
        (fun x hx => hc.le.trans (hmem_u x hx).1)
        (fun x hx => (hmem_u x hx).2) hy
    have hgradW : |resolverGradReal p w y| ≤ BG := by
      exact resolverGrad_sup_le_of_bounded p hcont_w
        (fun x hx => hc.le.trans (hmem_w x hx).1)
        (fun x hx => (hmem_w x hx).2) hy
    have hgradDiff : |resolverGradReal p u y - resolverGradReal p w y| ≤ LG * d := by
      simpa [LG, mul_assoc] using
        (resolverGrad_diff_sup_le_of_pos_bounded
          p hc hcont_u hcont_w hmem_u hmem_w hlift hy)
    have hRu : 0 ≤ intervalDomainLift (intervalNeumannResolverR p u) y := by
      simp only [intervalDomainLift, dif_pos hy]
      exact resolverR_nonneg_of_continuous_nonneg p hu_cont
        (fun x => hc.le.trans (hu_floor x)) ⟨y, hy⟩
    have hRw : 0 ≤ intervalDomainLift (intervalNeumannResolverR p w) y := by
      simp only [intervalDomainLift, dif_pos hy]
      exact resolverR_nonneg_of_continuous_nonneg p hw_cont
        (fun x => hc.le.trans (hw_floor x)) ⟨y, hy⟩
    have hRdiff :
        |intervalDomainLift (intervalNeumannResolverR p u) y -
          intervalDomainLift (intervalNeumannResolverR p w) y| ≤ LR * d := by
      simpa [LR, intervalDomainLift, hy, mul_assoc] using
        (resolverValue_diff_sup_le_of_pos_bounded
          p hc hcont_u hcont_w hmem_u hmem_w hlift ⟨y, hy⟩)
    have hmass : |intervalDomainLift w y ^ p.m| ≤ M ^ p.m := by
      rw [abs_of_nonneg (Real.rpow_nonneg (hc.le.trans (hmem_w y hy).1) _)]
      exact Real.rpow_le_rpow (hc.le.trans (hmem_w y hy).1)
        (hmem_w y hy).2 p.hm.le
    simpa [LA, BG, LG, LR] using
      (chemFlux_div_lipschitz_with_massLip p.hβ hmass hgradU hgradW
        hRu hRw had hgradDiff hRdiff (Real.rpow_nonneg hM.le _)
        hBG hLA hLG hLR hd_nn)
  · have hcoef : 0 ≤ LA * BG + M ^ p.m * LG +
        M ^ p.m * BG * p.β * LR := by
      exact add_nonneg
        (add_nonneg (mul_nonneg hLA hBG)
          (mul_nonneg (Real.rpow_nonneg hM.le _) hLG))
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg (Real.rpow_nonneg hM.le _) hBG) p.hβ)
          hLR)
    simp [intervalDomainLift, hy, Real.zero_rpow p.hm.ne']
    simpa [LA, BG, LG, LR] using mul_nonneg hcoef hd_nn
