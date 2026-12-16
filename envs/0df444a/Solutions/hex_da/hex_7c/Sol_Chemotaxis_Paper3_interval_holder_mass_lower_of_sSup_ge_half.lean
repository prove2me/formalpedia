-- Prove2me | solution 1 for Chemotaxis.Paper3.interval_holder_mass_lower_of_sSup_ge_half
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:46:07.218961+00:00
-- url     : https://prove2.me/submissions/55ec7086-a5f8-4c2e-9fe3-9d36bd2a9627

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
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
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Filter Set Topology MeasureTheory

theorem solution
    {f : ℝ → ℝ} {c G : ℝ} (hc : 0 < c) (hG : 0 ≤ G)
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hnonneg : ∀ x, 0 ≤ f x)
    (hhol : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |f x - f y| ≤ G * |x - y| ^ ((1 : ℝ) / 2))
    (hsup : c / 2 ≤ sSup (f '' Set.Icc (0 : ℝ) 1)) :
    c * min (1 / 2 : ℝ) ((c / (8 * (G + 1))) ^ 2) / 4 ≤
      ∫ x in (0 : ℝ)..1, f x := by
  let ell : ℝ := min (1 / 2 : ℝ) ((c / (8 * (G + 1))) ^ 2)
  have hG1 : 0 < G + 1 := by linarith
  have hfrac : 0 < c / (8 * (G + 1)) := div_pos hc (by positivity)
  have hellPos : 0 < ell := by
    dsimp [ell]; exact lt_min (by norm_num) (by positivity)
  have hellHalf : ell ≤ 1 / 2 := by dsimp [ell]; exact min_le_left _ _
  have hellFrac : ell ≤ (c / (8 * (G + 1))) ^ 2 := by dsimp [ell]; exact min_le_right _ _
  have hsqrtell : ell ^ ((1 : ℝ) / 2) ≤ c / (8 * (G + 1)) := by
    have h1 : ell ^ ((1 : ℝ) / 2) ≤ ((c / (8 * (G + 1))) ^ 2) ^ ((1:ℝ)/2) :=
      Real.rpow_le_rpow hellPos.le hellFrac (by norm_num)
    have h2 : ((c / (8 * (G + 1))) ^ 2) ^ ((1:ℝ)/2) = c / (8 * (G + 1)) := by
      rw [show ((c / (8 * (G + 1))) ^ 2) = (c / (8 * (G + 1))) ^ (2:ℕ) from rfl,
        ← Real.rpow_natCast (c / (8 * (G + 1))) 2, ← Real.rpow_mul hfrac.le]
      norm_num
    rwa [h2] at h1
  have hGell : G * ell ^ ((1 : ℝ) / 2) ≤ c / 8 := by
    calc G * ell ^ ((1:ℝ)/2) ≤ G * (c / (8 * (G + 1))) :=
          mul_le_mul_of_nonneg_left hsqrtell hG
      _ ≤ (G + 1) * (c / (8 * (G + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc.le (by positivity))
      _ = c / 8 := by field_simp
  obtain ⟨x₀, hx₀, hxmax, _⟩ :=
    isCompact_Icc.exists_sSup_image_eq_and_ge
      (Set.nonempty_Icc.mpr (by norm_num)) hcont
  have hxvalue : c / 2 ≤ f x₀ := by rwa [← hxmax]
  have hfint : IntervalIntegrable f volume (0 : ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hcont
  have hnonnegAe : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] f :=
    Filter.Eventually.of_forall hnonneg
  have hdrop_of : ∀ y ∈ Set.Icc (0 : ℝ) 1, |x₀ - y| ≤ ell → c / 4 ≤ f y := by
    intro y hy hdist
    have hpow : |x₀ - y| ^ ((1:ℝ)/2) ≤ ell ^ ((1:ℝ)/2) :=
      Real.rpow_le_rpow (abs_nonneg _) hdist (by norm_num)
    have hdrop : f x₀ - f y ≤ G * ell ^ ((1:ℝ)/2) :=
      (le_abs_self (f x₀ - f y)).trans
        ((hhol x₀ hx₀ y hy).trans (mul_le_mul_of_nonneg_left hpow hG))
    linarith
  by_cases hxleft : x₀ ≤ 1 / 2
  · have hright : x₀ + ell ≤ 1 := by linarith
    have hsub : Set.Icc x₀ (x₀ + ell) ⊆ Set.Icc (0 : ℝ) 1 := fun y hy =>
      ⟨le_trans hx₀.1 hy.1, le_trans hy.2 hright⟩
    have hpoint : ∀ y ∈ Set.Icc x₀ (x₀ + ell), c / 4 ≤ f y := fun y hy =>
      hdrop_of y (hsub hy) (by rw [abs_of_nonpos (sub_nonpos.mpr hy.1)]; linarith [hy.2])
    have hmonoSub : ∫ y in x₀..(x₀ + ell), c / 4 ≤ ∫ y in x₀..(x₀ + ell), f y :=
      intervalIntegral.integral_mono_on (by linarith [hellPos])
        intervalIntegrable_const
        ((hcont.mono hsub).intervalIntegrable_of_Icc (by linarith [hellPos])) hpoint
    have hsubFull : (∫ y in x₀..(x₀ + ell), f y) ≤ ∫ y in (0 : ℝ)..1, f y :=
      intervalIntegral.integral_mono_interval hx₀.1 (by linarith [hellPos])
        hright hnonnegAe hfint
    have hconst : (∫ _y in x₀..(x₀ + ell), c / 4) = c * ell / 4 := by
      simp [intervalIntegral.integral_const]; ring
    rw [hconst] at hmonoSub
    exact hmonoSub.trans hsubFull
  · have hxright : 1 / 2 < x₀ := lt_of_not_ge hxleft
    have hleft : 0 ≤ x₀ - ell := by linarith
    have hsub : Set.Icc (x₀ - ell) x₀ ⊆ Set.Icc (0 : ℝ) 1 := fun y hy =>
      ⟨le_trans hleft hy.1, le_trans hy.2 hx₀.2⟩
    have hpoint : ∀ y ∈ Set.Icc (x₀ - ell) x₀, c / 4 ≤ f y := fun y hy =>
      hdrop_of y (hsub hy) (by rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]; linarith [hy.1])
    have hmonoSub : ∫ y in (x₀ - ell)..x₀, c / 4 ≤ ∫ y in (x₀ - ell)..x₀, f y :=
      intervalIntegral.integral_mono_on (by linarith [hellPos])
        intervalIntegrable_const
        ((hcont.mono hsub).intervalIntegrable_of_Icc (by linarith [hellPos])) hpoint
    have hsubFull : (∫ y in (x₀ - ell)..x₀, f y) ≤ ∫ y in (0 : ℝ)..1, f y :=
      intervalIntegral.integral_mono_interval hleft (by linarith [hellPos])
        hx₀.2 hnonnegAe hfint
    have hconst : (∫ _y in (x₀ - ell)..x₀, c / 4) = c * ell / 4 := by
      simp [intervalIntegral.integral_const]; ring
    rw [hconst] at hmonoSub
    exact hmonoSub.trans hsubFull
