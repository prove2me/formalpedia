-- Prove2me | Theorems.hex_38.hex_78.Thm_Chemotaxis_Paper3_generalM_liminf_ge_of_RightLowerDiniGE
-- name    : Chemotaxis.Paper3.generalM_liminf_ge_of_RightLowerDiniGE
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:15:02.911654+00:00
-- url     : https://prove2.me/theorems/38780e84-260e-5250-95b6-3ea7264d846a
-- title:
--   Conditional asymptotic lower bound for a function satisfying a right Dini-type differential inequality with a logistic nonlinearity
-- statement:
--   Let $a,b,\chi_0,\mu,\alpha>0$, $m>1$ and $\beta\ge 1$ be fixed parameters. Put $\Theta(s)=s^{s}(1+s)^{-(1+s)}$ for $s\ge 0$, with the convention $0^{0}=1$, so that $\Theta(\beta-1)=(\beta-1)^{\beta-1}\beta^{-\beta}$. Define the scalar function
--
--   $$
--   f(w)=a\,w-b\,w^{1+\alpha}-\chi_0\,\mu\,\Theta(\beta-1)\,w^{m},\qquad w\ge 0 .
--   $$
--
--   Let $z:\mathbb R\to\mathbb R$ be a function and let $T_0>0$. Assume the following.
--
--   1. $z$ is continuous on $[T_0,T]$ for every $T\ge T_0$, and $z(T_0)>0$.
--
--   2. For every $t>0$ and every real number $q<f(z(t))$ there are points $s>t$ arbitrarily close to $t$ with
--   $$
--   \frac{z(s)-z(t)}{s-t}>q .
--   $$
--   In other words, the upper right Dini derivative of $z$ at $t$ is at least $f(z(t))$ for every $t>0$.
--
--   3. The set of real numbers $c$ such that $z(t)\ge c$ for all sufficiently large $t$ is bounded above.
--
--   Then, with $\liminf$ denoting the limit inferior as $t\to\infty$,
--
--   $$
--   \min\Bigl\{1,\ \frac{a}{\,b+\chi_0\,\mu\,\Theta(\beta-1)\,}\Bigr\}^{\max\{1/(m-1),\,1/\alpha\}}\le\liminf_{t\to\infty} z(t).
--   $$
--
--   The result is a conditional comparison statement for the scalar differential inequality $\dot z\ge f(z)$ in the generalized sense of assumption 2. Under the stated continuity, positivity and cobounded hypotheses, it gives a lower bound for $\liminf_{t\to\infty}z(t)$ that depends only on the parameters $a$, $b$, $\chi_0$, $\mu$, $\alpha$, $m$ and $\beta$.
-- source:
--   Chemotaxis/Paper3/GeneralMScalarDiniExact.lean, lines 74-178, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_e3.hex_6b.Def_Chemotaxis_Paper3_IntervalDomainPersistenceDiniCriterion
import Definitions.hex_53.hex_1a.Def_Chemotaxis_Paper3_IntervalDomainPersistenceGeneralMMinPoint
import Definitions.hex_e5.hex_1a.Def_Chemotaxis_Paper3_IntervalDomainPersistenceLogistic
import Mathlib

set_option maxSynthPendingDepth 3

open Filter Topology
open Chemotaxis.Paper2
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.generalM_liminf_ge_of_RightLowerDiniGE
    {p : CM2Params} {z : ℝ → ℝ} {T0 : ℝ}
    (ha : 0 < p.a) (hb : 0 < p.b) (hχ0 : 0 < p.χ₀)
    (hm : 1 < p.m) (hβ : 1 ≤ p.β)
    (hcont : ∀ T, T0 ≤ T → ContinuousOn z (Set.Icc T0 T))
    (hD : RightLowerDiniGE z (generalMLogisticRhs p) (Set.Ioi 0))
    (hT0 : 0 < T0) (hz0 : 0 < z T0)
    (hcobdd : IsCoboundedUnder GE.ge atTop z) :
    theorem21Part3LowerU p ≤ Filter.liminf z atTop := by sorry
