-- Prove2me | Theorems.hex_3b.hex_8d.Thm_Chemotaxis_Paper2_IntervalDomainMChiNonpos_interior_max_point_of_solution_M
-- name    : Chemotaxis.Paper2.IntervalDomainMChiNonpos.interior_max_point_of_solution_M
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:34.246863+00:00
-- url     : https://prove2.me/theorems/3b8d4ecb-672b-533c-91bf-a5c39a141110
-- title:
--   Conditional time derivative bound at an interior spatial maximum
-- statement:
--   Let $T>0$ and let $u$ and $v$ be the population density and chemical concentration of a classical solution on the unit interval. At every time $0<s<T$, assume $u(s,y)>0$ and $v(s,y)\ge0$ for every $y\in[0,1]$. In the interior the solution satisfies
--   $$
--   \partial_s u=\partial_{yy}u-\chi_0\partial_y\!\left(\frac{u^m\partial_y v}{(1+v)^\beta}\right)+u(a-bu^\alpha),\qquad 0=\partial_{yy}v-\mu v+\nu u^\gamma.
--   $$
--   Both spatial derivatives vanish at $y=0$ and $y=1$ for $0<s<T$. The real parameters $a,b\ge0$ are the growth and damping coefficients, $\alpha>0$ is the damping exponent, $m>0$ is the density exponent in the flux, $\beta\ge0$ is the sensitivity exponent, $\mu,\nu>0$ are the chemical decay and production coefficients, and $\gamma>0$ is the production exponent. The parameter set also allows a positive integer $N$, which does not enter the interval equations. The estimate is conditional on the real chemotactic coefficient satisfying $\chi_0\le0$. For any $0<t<T$ and any $x\in(0,1)$ such that $u(t,y)\le u(t,x)$ for every $y\in[0,1]$, one has
--   $$
--   \partial_t u(t,x)\le u(t,x)\bigl(a-bu(t,x)^\alpha\bigr).
--   $$
--
--   This is a pointwise upper bound by the logistic reaction at an interior maximizer over the entire closed interval. It bounds the time derivative at the fixed spatial point $x$ and does not assert a bound at an endpoint.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMChiNonposMax.lean, lines 23-149, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology
open Set
open Chemotaxis

theorem Chemotaxis.Paper2.IntervalDomainMChiNonpos.interior_max_point_of_solution_M
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    {x : intervalDomainPoint}
    (hχ : p.χ₀ ≤ 0)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1)
    (hmax : ∀ y, u t y ≤ u t x) :
    intervalDomain.timeDeriv u t x ≤
      intervalDomainLift (u t) x.1 *
        (p.a - p.b * intervalDomainLift (u t) x.1 ^ p.α) := by sorry
