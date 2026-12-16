-- Prove2me | Theorems.hex_3b.hex_83.Thm_Chemotaxis_Paper3_intervalDomain_Theorem_2_5_EventualGlobalStabilityFormula_sharp
-- name    : Chemotaxis.Paper3.intervalDomain_Theorem_2_5_EventualGlobalStabilityFormula_sharp
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T05:58:01.844891+00:00
-- url     : https://prove2.me/theorems/3b8311d8-5218-5484-99d0-99463301f33a
-- title:
--   Conditional eventual global exponential stability on the unit interval with the sharp Poincaré constant
-- statement:
--   Consider the one-dimensional minimal chemotaxis system on $[0,1]$. The spatial dimension is $N=1$, the population reaction coefficients are $a=b=0$, the model exponent is $m=1$, and the sensitivity exponent satisfies $\beta\ge 1$. The positive exponent $\alpha$ belongs to the population reaction term and plays no role when $a=b=0$. Let $\gamma>0$ be the exponent of chemical production, let $\mu>0$ and $\nu>0$ be the chemical decay and production coefficients, and let $\chi_0$ be the chemotactic sensitivity coefficient. For population density $u$ and chemical concentration $v$, the equations at time $t>0$ and position $x\in(0,1)$ are
--
--   $$
--   \partial_t u=\partial_{xx}u-\chi_0\partial_x\!\left(\frac{u\,\partial_x v}{(1+v)^\beta}\right),\qquad 0=\partial_{xx}v-\mu v+\nu u^\gamma.
--   $$
--
--   Both fields satisfy homogeneous Neumann conditions at $x=0$ and $x=1$ for every $t>0$, with their one-sided spatial derivatives from within the interval equal to zero. The solution class consists of global classical solutions with $u(t,x)>0$ and $v(t,x)\ge 0$ for every $t>0$ and $x\in[0,1]$, whose density is bounded in the spatial supremum norm for all sufficiently large $t$. The norm $\|f\|_\infty$ is the supremum of $|f|$ over $[0,1]$.
--
--   For each $u_*>0$, restrict attention to solutions with $\int_0^1 u(t,x)\,dx=u_*$ for every $t>0$, and set $v_*=(\nu/\mu)u_*^\gamma$. For the fixed parameters and $u_*$, use an orbit-independent pair $(U,L)$ selected from the positive pairs for which every solution in this mass class satisfies $\|u(t,\cdot)\|_\infty\le U$ eventually and $v(t,x)\ge L$ for every $x\in[0,1]$ eventually, with a starting time that may depend on the solution. If no such pair exists, use $(U,L)=(1,1)$ in the threshold formulas.
--
--   Define $B=2(2\beta-1)/\max\{2,\gamma\}$, and let $G=u_*^{\gamma-1}U$ when $\gamma\le 1$ and $G=\gamma U^\gamma$ when $\gamma>1$. The two sensitivity thresholds are
--
--   $$
--   H_1=\min\!\left\{\frac B2,\sqrt B,\frac{2\pi\sqrt{\mu}\,(1+L)^\beta}{\nu G}\right\},\qquad H_2=\min\!\left\{\frac B2,\sqrt B,\frac{\mu(1+L)^\beta}{\nu U}\right\}.
--   $$
--
--   The third entry of $H_1$ uses the first nonzero Neumann eigenvalue $\pi^2$ of the unit interval, so that $2\sqrt{\mu\pi^2}=2\pi\sqrt\mu$. The result is conditional on either $0<\chi_0<H_1$ or both $\gamma=1$ and $0<\chi_0<H_2$. Under this condition, every solution in the prescribed mass class has the following properties.
--
--   1. The population density converges uniformly to $u_*$ on $[0,1]$, so $\|u(t,\cdot)-u_*\|_\infty\to 0$ as $t\to\infty$.
--
--   2. There exist a prefactor $C>0$, a rate $r>0$ and a starting time $t_0>0$, allowed to depend on the solution, such that
--   $$
--   \|u(t,\cdot)-u_*\|_{C^1}+\|v(t,\cdot)-v_*\|_{C^1}\le C\exp(-rt)\qquad\text{for every }t\ge t_0.
--   $$
--   Here the equilibrium values are identified with constant functions, and the $C^1$ norm of a profile is the supremum of its absolute value plus the supremum of the absolute value of its spatial derivative.
--
--   This is the printed threshold of the original statement, with the first Neumann eigenvalue $\pi^2$ in place of the weaker constant $1$ used in the earlier eventual form. The conclusion is eventual, as in that form, and does not assert an estimate starting at time zero.
--
--   See also Chen–Ruau–Shen II (arXiv 2604.02599v1), Theorem 2.5, PDF p. 13.
-- source:
--   Chemotaxis/Paper3/IntervalDomainTheorem25EventualSharp.lean, lines 126-148, Chemotaxis Lean formalization, commit 5321d0d3534f81b69039a6ee023513f69f93ab43

import Definitions.hex_65.hex_2e.Def_Chemotaxis_Paper3_IntervalDomainMinimalSignalFloor
import Definitions.hex_dc.hex_3b.Def_Chemotaxis_Paper3_IntervalDomainSectorial
import Definitions.hex_06.hex_a4.Def_Chemotaxis_Paper3_MinimalFormulaEigenvalue
import Mathlib

set_option maxSynthPendingDepth 3

open Filter Topology Set
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1

theorem Chemotaxis.Paper3.intervalDomain_Theorem_2_5_EventualGlobalStabilityFormula_sharp
    (p : CM2Params) (hN : p.N = 1) :
    Theorem_2_5_EventualGlobalStabilityFormulaAt intervalDomain p
      intervalDomainSectorialStabilityNorms (Real.pi ^ 2)
      (fun uStar =>
        (intervalDomainMinimalEventualBoxConstants p uStar).1)
      (fun uStar =>
        (intervalDomainMinimalEventualBoxConstants p uStar).2) := by sorry
