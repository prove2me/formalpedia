-- Prove2me | Theorems.hex_44.hex_8e.Thm_Chemotaxis_Paper3_intervalDomainM_Theorem_2_4_EventualGlobalStabilityFormula
-- name    : Chemotaxis.Paper3.intervalDomainM_Theorem_2_4_EventualGlobalStabilityFormula
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:01:59.026876+00:00
-- url     : https://prove2.me/theorems/448eeede-de5d-529b-92f9-ee7f134c6ee4
-- title:
--   Conditional eventual exponential stability of the positive equilibrium for nonlinear chemotaxis on the unit interval
-- statement:
--   Consider the parabolic–elliptic chemotaxis system on $[0,1]$ with interior $(0,1)$ and boundary $\{0,1\}$. For time $t>0$ and position $x\in(0,1)$, the population density $u=u(t,x)$ and the signal concentration $v=v(t,x)$ satisfy
--
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\!\left(\frac{u^m v_x}{(1+v)^\beta}\right)+au-bu^{\alpha+1},\qquad 0=v_{xx}-\mu v+\nu u^\gamma.
--   $$
--
--   Subscripts denote partial derivatives. Both spatial derivatives $u_x$ and $v_x$ vanish at $0$ and $1$, with the derivative taken from the right at $0$ and from the left at $1$. The parameter family includes a positive integer $N$ as a dimension parameter, while the spatial domain in this result is fixed to the unit interval. The real parameters $a>0$ and $b>0$ are the growth and damping coefficients, $\alpha>0$ is the damping exponent in the factor $u^\alpha$, $\gamma>0$ is the signal production exponent, $m>0$ is the chemotactic flux exponent, $\mu>0$ is the signal decay coefficient, $\nu>0$ is the signal production coefficient, $\beta\ge0$ is the sensitivity attenuation exponent, and $\chi_0$ is the chemotactic sensitivity coefficient. There is no common sign restriction on $\chi_0$ beyond those in the individual alternatives below. The constant positive equilibrium has population and signal values
--
--   $$
--   u_*=(a/b)^{1/\alpha},\qquad v_*=\frac{\nu}{\mu}u_*^\gamma.
--   $$
--
--   Let $M$ be the normalized Neumann resolvent gradient coefficient on the interval, given by
--
--   $$
--   M=2\sqrt{\mu}\left(\sum_{k=0}^{\infty}\left(\frac{k\pi}{\mu+(k\pi)^2}\right)^2\right)^{1/2}.
--   $$
--
--   Here $k$ ranges over the nonnegative integers, $\pi$ is the circle constant, and $(k\pi)^2$ is the corresponding Neumann eigenvalue. Write $B(\beta)$ for the coefficient multiplying $v_*$ in the first threshold, $K(\alpha,\gamma)$ for the coefficient depending on the damping and production exponents, $L$ for the parameter-dependent lower signal level entering the second and fourth thresholds, and $H$ for the parameter-dependent sensitivity cap in those same thresholds. Define the four sensitivity thresholds $S_1,S_2,S_3,S_4$ by
--
--   $$
--   \begin{aligned}
--   S_1&=\sqrt{\frac{16b\mu(1+B(\beta)v_*)}{(2m-1)\nu^2K(\alpha,\gamma)u_*^{2\gamma-\alpha+2m-2}}},\\
--   S_2&=\min\!\left\{H,\sqrt{\frac{16b\mu(1+L)^{2\beta}}{(2m-1)\nu^2K(\alpha,\gamma)u_*^{2\gamma-\alpha+2m-2}}}\right\},\\
--   S_3&=\frac{a}{\nu u_*^{m+\gamma-1}(2+\beta v_*M^2)},\\
--   S_4&=\min\{H,(1+L)^\beta S_3\}.
--   \end{aligned}
--   $$
--
--   The stability result is conditional on at least one of the following four alternatives. Let $d_\beta=0$ when $\beta=0$ and $d_\beta=\gamma$ otherwise.
--
--   $$
--   \begin{aligned}
--   & m\ge1,\quad \alpha+1\ge2\gamma,\quad 0<\chi_0<S_1,\\
--   \text{or}\quad & m\ge1,\quad \beta\ge1,\quad \alpha+1\ge2\gamma,\quad 0<\chi_0<S_2,\\
--   \text{or}\quad & m\ge1,\quad \gamma\ge1,\quad \alpha+1\ge m+\gamma+d_\beta,\quad \chi_0<S_3,\\
--   \text{or}\quad & m\ge1,\quad \beta\ge1,\quad \gamma\ge1,\quad \alpha+1\ge m+2\gamma,\quad \chi_0<S_4.
--   \end{aligned}
--   $$
--
--   Under this condition, the conclusions apply to every global classical solution pair with bounded continuous initial population, with $u$ bounded uniformly in space and time, and with $u(t,x)>0$ at every $t>0$ and $x\in(0,1)$. No positive spatial lower bound is assumed. On each finite time interval of length $T>0$, the classical regularity includes twice continuously differentiable spatial slices in the interior for $0<t<T$ and continuously differentiable time slices for both components at every $x\in[0,1]$, with joint continuity of the population time derivative in the space-time interior. Write $\|f\|_\infty=\sup_{x\in[0,1]}|f(x)|$ for the supremum norm of a spatial function $f$, where $|\cdot|$ denotes absolute value, and write $\|f\|_{C^1}=\|f\|_\infty+\|f_x\|_\infty$ for the spatial $C^1$ gauge.
--
--   1. The population converges uniformly to its equilibrium value.
--
--   $$
--   \lim_{t\to\infty}\|u(t,\cdot)-u_*\|_\infty=0.
--   $$
--
--   2. For each such solution pair there exist a constant $C>0$, a rate $r>0$, and a starting time $t_0>0$ such that
--
--   $$
--   \|u(t,\cdot)-u_*\|_{C^1}+\|v(t,\cdot)-v_*\|_{C^1}\le C e^{-rt}\qquad\text{for every }t\ge t_0.
--   $$
--
--   The precise role of the result is to give a conditional stability criterion for already global bounded solutions of the Neumann system with the general $u^m$ flux. The uniform convergence conclusion concerns the population alone, whereas the eventual exponential estimate concerns both components in their original variables. The estimate is eventual and its constants may depend on the solution.
--
--   See also Chen–Ruau–Shen II (arXiv 2604.02599v1), Theorem 2.4, PDF p. 12.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMTheorem24Eventual.lean, lines 78-103, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ed.hex_93.Def_Chemotaxis_Paper3_EventualGlobalStability
import Definitions.hex_af.hex_28.Def_Chemotaxis_Paper3_IntervalDomainMSectorial
import Definitions.hex_39.hex_b9.Def_Chemotaxis_Paper3_IntervalDomainResolverOscillation
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1

theorem Chemotaxis.Paper3.intervalDomainM_Theorem_2_4_EventualGlobalStabilityFormula
    (p : CM2Params) :
    Theorem_2_4_EventualGlobalStabilityFormula intervalDomainM p
      intervalDomainMSectorialStabilityNorms
      (unitIntervalNormalizedResolverGradientConstant p) := by sorry
