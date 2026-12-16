-- Prove2me | Theorems.hex_2f.hex_51.Thm_Chemotaxis_Paper3_intervalDomainM_classical_linearSuperSolution
-- name    : Chemotaxis.Paper3.intervalDomainM_classical_linearSuperSolution
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:13:47.823452+00:00
-- url     : https://prove2.me/theorems/2f51856a-963e-5b70-a49d-8a849ac90955
-- title:
--   Conditional linear Neumann supersolution on a restarted time interval
-- statement:
--   Let $(u,v)$ be a classical population and signal pair on the unit interval with time horizon $T>0$. At every time $0<t<T$, assume $u>0$ and $v\ge0$ on $[0,1]$. In the interior the equations are $u_t=u_{xx}-\chi_0\partial_x(u^m q)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, where $q=(1+v)^{-\beta}v_x$. The spatial derivatives of $u$ and $v$ vanish at both endpoints. Here $m>0$ is the flux exponent, $\chi_0$ is the real sensitivity coefficient, $\beta\ge0$ is the signal saturation exponent, $a\ge0$ is the population growth coefficient, $b\ge0$ is the damping coefficient, and $\alpha>0$ is the damping exponent. The signal decay and production coefficients are $\mu>0$ and $\nu>0$, and the production exponent is $\gamma>0$.
--
--   The supersolution statement is conditional on the following time and bound hypotheses. Choose a restart time $s>0$ and a duration $L\ge0$ with $s+L<T$. Assume that $M\ge0$ and that $u(s+r,x)\le M$ for every $r\in[0,L]$ and every $x\in[0,1]$. Write $w(r,x)=u(s+r,x)$, with constant extension in space at each endpoint. With all quantities on the right evaluated at $(s+r,x)$, define the drift coefficient $B=-\chi_0m u^{m-1}q$ and the reaction coefficient $C=a-bu^\alpha-\chi_0u^{m-1}q_x$, where $q_x$ is the spatial derivative of $q$ in the interior.
--
--   The field $w$ is continuous and bounded on $[0,L]\times[0,1]$. For $0<r<L$ it has a time derivative and a first spatial derivative on the closed interval, and a second spatial derivative in the interior. It satisfies
--   $$
--   w_r-w_{xx}-Bw_x-Cw\ge0\quad (0<r<L,\ 0<x<1),\qquad w_x(r,0)=w_x(r,1)=0\quad (0<r<L).
--   $$
--   Subscripts $r$ and $x$ denote derivatives in restarted time and space, respectively.
--
--   The result places the restarted population trajectory in the class of classical supersolutions for a linear parabolic comparison problem with homogeneous Neumann data. The coefficients are determined by the given trajectory.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMLinearSuperSolution.lean, lines 44-171, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_a9.hex_eb.Def_Chemotaxis_Paper2_IntervalBFormSquareHeatT0Restart
import Definitions.hex_63.hex_41.Def_Chemotaxis_Paper3_IntervalClassicalClampField
import Definitions.hex_c6.hex_95.Def_Chemotaxis_Paper3_IntervalDomainMLinearCoefficients
import Mathlib

set_option maxSynthPendingDepth 3

open Set Filter Topology
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.BFormPositiveDatumNegPart
open Chemotaxis.PDE.ParabolicMaxPrinciple

theorem Chemotaxis.Paper3.intervalDomainM_classical_linearSuperSolution
    {p : CM2Params} {T s L M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hs : 0 < s) (_hL : 0 ≤ L) (hsLT : s + L < T) (hM : 0 ≤ M)
    (hu_le : ∀ r ∈ Set.Icc (0 : ℝ) L,
      ∀ x : intervalDomainPoint, u (s + r) x ≤ M) :
    IsClassicalNeumannLinearDriftSuperSolution L
      (restartTimeShift s (intervalDomainMLinearDrift p u v))
      (restartTimeShift s (intervalDomainMLinearReaction p u v))
      (restartTimeShift s (classicalClampField u)) := by sorry
