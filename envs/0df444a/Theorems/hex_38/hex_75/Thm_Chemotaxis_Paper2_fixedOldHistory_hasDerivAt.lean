-- Prove2me | Theorems.hex_38.hex_75.Thm_Chemotaxis_Paper2_fixedOldHistory_hasDerivAt
-- name    : Chemotaxis.Paper2.fixedOldHistory_hasDerivAt
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:01:57.102255+00:00
-- url     : https://prove2.me/theorems/38758c61-be5c-5c4a-be2a-9cede0dc28f8
-- title:
--   Conditional time derivative of a Duhamel integral over a fixed past interval
-- statement:
--   Let $a$ and $t$ be real times with $0\le a<t$, where $a$ is the fixed upper limit of integration and $t$ is the time of differentiation. Let $H(s,y)$ be a real source defined for all real source times $s$ and spatial arguments $y$. Assume that $H$ is jointly measurable, that $H(s,\cdot)$ is continuous on $\mathbb R$ and integrable with respect to Lebesgue measure restricted to $[0,1]$ for every $s\in\mathbb R$, and that $|H(s,y)|\le C$ for all real $s,y$ for a real constant $C\ge 0$. Fix an observation point $x\in[0,1]$. Write $S_\sigma$ for the full interval semigroup at time lag $\sigma$. Under these hypotheses the following derivative identity holds, with $r$ the time variable and $z$ the real spatial differentiation variable.
--
--   $$
--   \left.\frac{d}{dr}\int_0^a \bigl(S_{r-s}H(s,\cdot)\bigr)(x)\,ds\right|_{r=t}
--   =
--   \int_0^a \left.\frac{d^2}{dz^2}\bigl(S_{t-s}H(s,\cdot)\bigr)(z)\right|_{z=x}\,ds.
--   $$
--
--   The identity identifies the time derivative of the contribution from the fixed source interval $[0,a]$ with the integral of the second spatial derivative of the propagated source. At the evaluation time all source times in that interval have a strictly positive lag.
-- source:
--   Chemotaxis/Paper2/IntervalFullDuhamelTimeDerivativeHolder.lean, lines 63-199, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_4d.hex_f9.Def_Chemotaxis_Paper2_IntervalFullDuhamelTimeDerivativeHolder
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

open MeasureTheory Filter Set Topology
open scoped Topology
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalMeasure)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)

theorem Chemotaxis.Paper2.fixedOldHistory_hasDerivAt
    {a t CQ : ℝ} (ha0 : 0 ≤ a) (hat : a < t) (hCQ : 0 ≤ CQ)
    {H : ℝ → ℝ → ℝ}
    (hH_meas : Measurable (Function.uncurry H))
    (hH_cont : ∀ s, Continuous (H s))
    (hH_int : ∀ s, Integrable (H s) (intervalMeasure 1))
    (hH_bound : ∀ s y, |H s y| ≤ CQ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun r : ℝ => ∫ s in (0 : ℝ)..a, fullDuhamelValueIntegrand H r s x)
      (∫ s in (0 : ℝ)..a, fullDuhamelHessIntegrand H t s x) t := by sorry
