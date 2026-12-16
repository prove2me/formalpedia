-- Prove2me | Theorems.hex_35.hex_ed.Thm_Chemotaxis_Paper3_intervalDomainM_massConstrainedSmallDataGlobalExistence_of_linearlyStable
-- name    : Chemotaxis.Paper3.intervalDomainM_massConstrainedSmallDataGlobalExistence_of_linearlyStable
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:25:50.723336+00:00
-- url     : https://prove2.me/theorems/35ed0bc0-8827-5768-8440-3532d8974cb2
-- title:
--   Conditional global classical existence for mass-matched small data at a linearly stable equilibrium
-- statement:
--   Consider the parabolic–elliptic chemotaxis system on $I=[0,1]$ with homogeneous Neumann conditions for the population density $u$ and the signal $v$ at both endpoints. The population equation has unit diffusion and chemotactic flux $\chi_0u^m(1+v)^{-\beta}\partial_xv$, where $\chi_0$ is the sensitivity coefficient, $m>0$ is the density exponent, $\beta\ge 0$ is the signal attenuation exponent, and $\partial_x$ denotes spatial differentiation. The elliptic signal equation is $-\partial_{xx}v+\mu v=\nu u^\gamma$, with removal coefficient $\mu>0$, production coefficient $\nu>0$, and production exponent $\gamma>0$. The logistic growth and damping coefficients are both zero. Let $u_*>0$ and $v_*\ge 0$ be constant equilibrium values satisfying $\mu v_*=\nu u_*^\gamma$. The result is conditional on strict linear stability in every nonconstant Neumann mode. Thus for each integer $n\ge 1$, the linear growth rate $\sigma(\lambda_n)$ at this equilibrium is negative, where $\lambda_n=n^2\pi^2$ is the corresponding eigenvalue of the negative Neumann Laplacian and $\pi$ is the circle constant.
--
--   There exists a radius $\delta>0$ such that every bounded, continuous, strictly positive initial density $u_0$ on $I$ satisfying
--   $$
--   \|u_0-u_*\|_{L^\infty(I)}<\delta
--   \quad\text{and}\quad
--   \int_0^1 u_0(x)\,dx=u_*
--   $$
--   admits a global classical solution $(u,v)$ with population initial trace $u_0$. Here $x$ is the spatial coordinate, the norm is the spatial supremum norm, and the mass constraint uses the fact that $I$ has length one.
--
--   The result supplies global classical existence in a supremum-norm neighborhood restricted to initial data of equilibrium mass. It does not assert convergence.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMMinimalSmallDataGlobalExistence.lean, lines 176-308, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8f.hex_23.Def_Chemotaxis_Paper3_EventualExponentialStability
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.PDE

theorem Chemotaxis.Paper3.intervalDomainM_massConstrainedSmallDataGlobalExistence_of_linearlyStable
    (p : CM2Params) {uStar vStar : ℝ}
    (ha0 : p.a = 0) (hb0 : p.b = 0)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hstable : LinearlyStable unitIntervalNeumannSpectrum p uStar vStar) :
    ∃ delta > 0,
      MassConstrainedSmallDataGlobalExistence
        intervalDomainM p uStar delta := by sorry
