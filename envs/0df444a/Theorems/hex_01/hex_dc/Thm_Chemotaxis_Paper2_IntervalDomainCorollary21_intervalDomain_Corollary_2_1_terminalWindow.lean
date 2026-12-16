-- Prove2me | Theorems.hex_01.hex_dc.Thm_Chemotaxis_Paper2_IntervalDomainCorollary21_intervalDomain_Corollary_2_1_terminalWindow
-- name    : Chemotaxis.Paper2.IntervalDomainCorollary21.intervalDomain_Corollary_2_1_terminalWindow
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:22:14.916313+00:00
-- url     : https://prove2.me/theorems/01dc80ca-2f3f-52ee-bb7f-c931353c3df7
-- title:
--   Conditional terminal-window bounds for cell-density power integrals on the unit interval
-- statement:
--   Fix a positive integer $N$ and real parameters $\alpha,\gamma,m,\mu,\nu>0$, $a,b,\beta\ge 0$, and $\chi_0\in\mathbb R$. Here $N$ enters the threshold for the assumed power bound, and $m$ does not enter the equations or estimates below. The parameters $a$ and $b$ govern cell growth and damping, $\alpha$ is the damping exponent, $\chi_0$ is the chemotactic coefficient, $\beta$ is the sensitivity exponent, and $\mu$, $\nu$, and $\gamma$ are the chemical decay rate, production coefficient, and production exponent, respectively.
--
--   For every $T>0$, let the real-valued functions $u(t,x)$ and $v(t,x)$ denote the cell density and chemical concentration at time $t$ and position $x\in[0,1]$. For every $0<t<T$, assume $u(t,x)>0$ and $v(t,x)\ge 0$ throughout $[0,1]$. Both spatial profiles are twice continuously differentiable on $(0,1)$ at each such time. At every $x\in[0,1]$, both time profiles are continuously differentiable on $(0,T)$, and $u_t$ is jointly continuous on $(0,T)\times(0,1)$. With subscripts denoting partial derivatives, the equations on $(0,T)\times(0,1)$ are
--   $$
--    u_t=u_{xx}-\chi_0\partial_x\!\left(\frac{u v_x}{(1+v)^\beta}\right)+u(a-bu^\alpha),\qquad 0=v_{xx}-\mu v+\nu u^\gamma.
--   $$
--   For every $0<t<T$, both functions satisfy homogeneous Neumann conditions at $x=0$ and $x=1$, meaning that their spatial derivatives taken from within the interval vanish at each endpoint.
--
--   The conclusion is conditional on the existence of a real exponent increment $\rho>0$ with the following two properties. For every real $\varepsilon>0$ and every real power $q>1$, there is a real constant $K$ such that, for every $0<t<T$,
--   $$
--   \int_0^1\frac{u^{q-1}|u_x||v_x|}{(1+v)^\beta}\,dx\le\varepsilon\int_0^1 u^{q-2}|u_x|^2\,dx+K\int_0^1 u^{q+\rho}\,dx.
--   $$
--   Here $\varepsilon$ is the coefficient of the gradient integral, $K$ is independent of $t$, and all integrands are evaluated at $(t,x)$ and integrated in the spatial variable $x$. For the same $\rho$, there must also exist a real exponent $q_0>\max\{1,\rho N/2\}$ and a real constant $C_0$ such that $\int_0^1 u(t,x)^{q_0}\,dx\le C_0$ for every $0<t<T$.
--
--   Under these assumptions, for every real $q>1$ and every anchor time $s$ with $0<s<T$, there is a real bound $C$ that is uniform over the terminal window $[s,T)$.
--   $$
--   \int_0^1 u(t,x)^q\,dx\le C\qquad\text{for every }s\le t<T.
--   $$
--
--   The result converts a uniform bound at one exponent above the stated threshold, together with the cross-diffusion estimate, into uniform control at every exponent greater than one on each positively anchored terminal window. It states this control directly on $[s,T)$ rather than merely recording a finite upper limit of the power integral as $t$ approaches $T$ from below.
--
--   See also Chen–Ruau–Shen I (arXiv 2512.14858v1), Corollary 2.1, PDF p. 21.
-- source:
--   Chemotaxis/Paper2/IntervalDomainCorollary21.lean, lines 42-60, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_e7.hex_08.Def_Chemotaxis_Paper2_IntervalDomainCorollary21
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
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainCorollary21

theorem Chemotaxis.Paper2.IntervalDomainCorollary21.intervalDomain_Corollary_2_1_terminalWindow
    (p : CM2Params) :
    Corollary_2_1_TerminalWindow p := by sorry
