-- Prove2me | Theorems.hex_3b.hex_18.Thm_Chemotaxis_Paper2_intervalDomain_Proposition_2_1
-- name    : Chemotaxis.Paper2.intervalDomain_Proposition_2_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:44:58.721748+00:00
-- url     : https://prove2.me/theorems/3b183365-fa03-598d-bec6-c46251ddcac1
-- title:
--   Spatial Lebesgue norm bound for the chemical concentration on the Neumann unit interval
-- statement:
--   Fix the model parameters. The parameter $N$ is a positive integer, $m$ is a positive real parameter, and neither enters the equations or the estimate below. The reaction exponent $\alpha$, chemical production exponent $\gamma$, chemical removal coefficient $\mu$, and chemical production coefficient $\nu$ are positive real numbers. The linear growth coefficient $a$, nonlinear damping coefficient $b$, and sensitivity exponent $\beta$ are nonnegative real numbers. The chemotactic coefficient $\chi_0$ is real with no sign restriction.
--
--   For every $T>0$, let $u$ and $v$ be real-valued functions of time $t$ and position $x\in[0,1]$ that form a classical solution on $(0,T)$. Here $u$ is the population density and $v$ is the chemical concentration. For each $0<t<T$, both spatial profiles are twice continuously differentiable on $(0,1)$, and $u(t,x)>0$ and $v(t,x)\ge 0$ for every $x\in[0,1]$. For each $x\in[0,1]$, both time profiles are continuously differentiable on $(0,T)$, and the time derivative of $u$ is jointly continuous on $(0,T)\times(0,1)$. In this open cylinder the equations are $\partial_t u=\partial_{xx}u-\chi_0\partial_x\bigl(u\,\partial_x v/(1+v)^\beta\bigr)+u(a-bu^\alpha)$ and $0=\partial_{xx}v-\mu v+\nu u^\gamma$, where $\partial_t$ denotes time differentiation and $\partial_x$ and $\partial_{xx}$ denote first and second spatial differentiation. At every $0<t<T$, both profiles satisfy homogeneous Neumann conditions, meaning that their inward one-sided spatial derivatives vanish at $x=0$ and $x=1$.
--
--   For every real exponent $q\ge 1$ and every $t$ with $0<t<T$,
--   $$
--   \|v(t,\cdot)\|_{L^q([0,1])}\le \frac{\nu}{\mu}\,\|u(t,\cdot)^\gamma\|_{L^q([0,1])}.
--   $$
--   The norms are spatial Lebesgue norms with respect to length measure on $[0,1]$, and $u(t,\cdot)^\gamma$ denotes the pointwise power of the density profile at time $t$.
--
--   The estimate gives same-time elliptic control of the chemical concentration by the density power in the same spatial Lebesgue norm, with bounding factor equal to the ratio of the chemical production and removal coefficients.
--
--   See also Chen–Ruau–Shen I (arXiv 2512.14858v1), Proposition 2.1, PDF p. 23.
-- source:
--   Chemotaxis/Paper2/IntervalDomainProposition21.lean, lines 385-406, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_43.hex_df.Def_Chemotaxis_Paper2_IntervalDomainLemma21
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
import Mathlib.Analysis.Convex.Integral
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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped ENNReal Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2.IntervalDomainLemma21
open Chemotaxis

theorem Chemotaxis.Paper2.intervalDomain_Proposition_2_1 (p : CM2Params) :
    Proposition_2_1 intervalDomain p intervalDomainSemigroupEstimateData := by sorry
