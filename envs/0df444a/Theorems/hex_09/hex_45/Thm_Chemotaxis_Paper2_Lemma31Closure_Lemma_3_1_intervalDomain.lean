-- Prove2me | Theorems.hex_09.hex_45.Thm_Chemotaxis_Paper2_Lemma31Closure_Lemma_3_1_intervalDomain
-- name    : Chemotaxis.Paper2.Lemma31Closure.Lemma_3_1_intervalDomain
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:36.888802+00:00
-- url     : https://prove2.me/theorems/09454f74-1e4d-5797-a3d7-df4c3845f517
-- title:
--   Conditional supremum norm monotonicity for a Neumann chemotaxis system on the unit interval
-- statement:
--   Fix a parameter tuple with a positive integer $N$, positive real parameters $\alpha,\gamma,m,\mu,\nu$, nonnegative real parameters $a,b,\beta$, and a real chemotactic coefficient $\chi_0$. The spatial domain is the closed unit interval $[0,1]$, with interior $(0,1)$ and endpoints $0$ and $1$. The parameters $N$ and $m$ do not enter the interval equations or the norm comparison.
--
--   For each of the two parameter regimes below, take any $T>0$ and any real-valued classical solution $(u,v)$ on $(0,T)\times[0,1]$, where $t$ is time, $x$ is position, $u$ is the population density, and $v$ is the chemical concentration. Assume $u(t,x)>0$ and $v(t,x)\ge 0$ at every point of this cylinder, including the spatial endpoints. At each time both spatial profiles are twice continuously differentiable on $(0,1)$, and at each point of $[0,1]$ both time profiles are continuously differentiable on $(0,T)$. The time derivative of $u$ is jointly continuous in the interior. The equations on $(0,T)\times(0,1)$ are
--   $$
--   \begin{aligned}
--   \partial_t u &= \partial_{xx}u-\chi_0\,\partial_x\!\left(\frac{u\,\partial_x v}{(1+v)^\beta}\right)+u(a-bu^\alpha),\\
--   0 &= \partial_{xx}v-\mu v+\nu u^\gamma.
--   \end{aligned}
--   $$
--   Here $\partial_t$ denotes the time derivative and $\partial_x$ and $\partial_{xx}$ denote the first and second spatial derivatives. The logistic reaction has linear growth rate $a$, damping coefficient $b$, and damping exponent $\alpha$. The chemical equation has removal rate $\mu$, production coefficient $\nu$, and production exponent $\gamma$, while $\beta$ governs the concentration dependence of the chemotactic flux. Both profiles satisfy homogeneous Neumann conditions at every $t\in(0,T)$, meaning that their right spatial derivatives at $0$ and their left spatial derivatives at $1$ vanish.
--
--   The two conclusions are conditional on $\chi_0\le 0$. Write $M(t)=\sup_{x\in[0,1]}|u(t,x)|$ for the spatial supremum norm at time $t$.
--
--   1. If $a>0$ and $b>0$, then for every $t_0$ with $0<t_0<T$ such that $M(t_0)>(a/b)^{1/\alpha}$, where $(a/b)^{1/\alpha}$ is the positive equilibrium density of the logistic reaction, the comparison holds for all times $t_1,t_2$ with $0<t_1\le t_2\le t_0$.
--   2. If $a=b=0$, the comparison holds for all times $t_1,t_2$ with $0<t_1\le t_2<T$, without a threshold condition.
--
--   In both conclusions the comparison is
--   $$
--   M(t_2)\le M(t_1).
--   $$
--
--   The result controls the population supremum norm at ordered pairs of positive times. With positive growth and damping, an above-equilibrium norm at the reference time gives nonincrease on the interval ending at that time. With no logistic reaction, nonincrease holds throughout the open solution time interval.
--
--   See also Chen–Ruau–Shen I (arXiv 2512.14858v1), Lemma 3.1, PDF p. 28.
-- source:
--   Chemotaxis/Paper2/IntervalLemma31Closure.lean, lines 950-959, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Set Filter Topology
open Chemotaxis

theorem Chemotaxis.Paper2.Lemma31Closure.Lemma_3_1_intervalDomain (p : CM2Params) :
    Lemma_3_1 Chemotaxis.IntervalDomain.intervalDomain p := by sorry
