-- Prove2me | Theorems.hex_19.hex_25.Thm_Chemotaxis_Paper3_conjugateMildM_chemDuhamel_deriv_positiveTime_explicit
-- name    : Chemotaxis.Paper3.conjugateMildM_chemDuhamel_deriv_positiveTime_explicit
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:04:03.225691+00:00
-- url     : https://prove2.me/theorems/19251190-de05-523c-af76-45481f6fd3f6
-- title:
--   Conditional positive-time bound for the differentiated chemotaxis Duhamel integrand with nonlinear mobility
-- statement:
--   Let $I=[0,1]$ and let $\mathcal P=(N,\alpha,\gamma,m,\mu,\nu,\chi_0,a,b,\beta)$ be the model parameters. Here $N$ is a positive integer parameter, $\alpha>0$ is the reaction exponent parameter, $\gamma>0$ is the signal production exponent, $m>0$ is the mobility exponent, $\mu>0$ is the signal decay coefficient, $\nu>0$ is the signal production coefficient, $\chi_0$ is an unrestricted real chemotactic sensitivity, $a,b\geq 0$ are the reaction coefficients, and $\beta\geq 0$ is the signal attenuation exponent. Let $u$ be a mild solution in the conjugate Neumann heat kernel formulation with datum $u_0\colon I\to\mathbb R$ and time horizon $T>0$. Assume that $u$ is jointly measurable in time and space, has continuous spatial slices at positive solution times, and satisfies $|u(t,x)|\leq M$ and $u(t,x)\geq c$ for every $0<t\leq T$ and $x\in I$, where $M,c>0$. The estimate is conditional on the extension of $u_0$ by zero outside $I$ being bounded in absolute value by $M$ at every real point and almost everywhere strongly measurable for Lebesgue measure restricted to $I$.
--
--   For a spatial density $w$, let $v_w$ be its elliptically resolved signal with homogeneous Neumann boundary conditions at $0$ and $1$. Write $Q(w)(y)=w(y)^m v_w'(y)/(1+v_w(y))^\beta$ for the flux on $I$, where the prime denotes the derivative in the spatial variable $y$. For heat evolution time $r$, the conjugate operator on a flux profile $f$ is $\mathcal B(r)f(x)=-\int_0^1 \partial_y K(r,x,y)f(y)\,dy$, where $K$ is the heat kernel with homogeneous Neumann boundary conditions on $I$ and $x,y$ are its spatial arguments. Let $0<\theta<1/2$ be a spatial Hölder exponent and let $\tau>0$ be a time delay. For every time $t$ with $\tau\leq t\leq T$ and then every $x\in I$,
--   $$
--   \left|\int_0^t \partial_x\bigl[\mathcal B(t-s)Q(u(s,\cdot))\bigr](x)\,ds\right|
--   \leq \frac{5\sqrt{2}}{2}(\tau/2)^{-1}M^m G T+2H(\tau/2)W_\theta\frac{T^{\theta/2}}{\theta/2}.
--   $$
--   Here $s$ is the integration time, $u(s,\cdot)$ is the spatial density at that time, and $\partial_x$ is the ordinary derivative in the real spatial argument of the kernel output, evaluated even at the endpoints. The signal gradient bound is $G=2\nu M^\gamma(\sum_{k=0}^\infty g_k^2)^{1/2}$, where $g_k$ is the gradient weight for mode $k$ of the Neumann elliptic resolver. The constant $H(\tau/2)$ is the spatial $\theta$-Hölder bound for the nonlinear flux on $[\tau/2,T]$ for the given parameters and density bounds. The constant $W_\theta$ is the weighted heat kernel Hessian bound at exponent $\theta$.
--
--   The estimate controls the time integral of the spatially differentiated chemotaxis integrand uniformly on the closed interval after a positive delay. The derivative is inside the time integral.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMExplicitPositiveTimeC1.lean, lines 338-480, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_e8.hex_8f.Def_Chemotaxis_Paper3_IntervalDomainMExplicitPositiveTimeC1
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
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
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

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Filter Set Topology
open Chemotaxis.IntervalDomain (intervalMeasure intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel weightedHeatHessConst)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFlux_div_lipschitz_with_massLip chemFluxMLifted_abs_le_of_pos_slice
  chemFluxMLifted_uncurry_measurable chemFluxMLifted_integrable_of_pos_slice
  chemFluxMLifted_continuousOn_Icc_of_pos_slice chemFluxMLifted_endpoint_zero
  chemFluxMLifted_endpoint_one)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.conjugateMildM_chemDuhamel_deriv_positiveTime_explicit
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {theta tau : ℝ} (htheta0 : 0 < theta)
    (hthetaHalf : theta < 1 / 2) (htau : 0 < tau) :
    ∀ t, tau ≤ t → t ≤ D.T → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |∫ s in (0 : ℝ)..t, deriv
        (fun z : ℝ => intervalConjugateKernelOperator (t - s)
          (chemFluxMLifted p (D.u s)) z) x| ≤
        paper3ChemDuhamelMDerivPositiveTimeConstant
          p D.c D.M D.T theta tau := by sorry
