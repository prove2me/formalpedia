-- Prove2me | Theorems.hex_04.hex_9d.Thm_Chemotaxis_Paper3_strong2MFloorCoefficient_exists_floor
-- name    : Chemotaxis.Paper3.strong2MFloorCoefficient_exists_floor
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:25:54.715012+00:00
-- url     : https://prove2.me/theorems/049d2792-1316-5a5f-87b7-129db2f06790
-- title:
--   Conditional positivity of the entropy production coefficient at an admissible signal floor
-- statement:
--   Let $N$ be a positive integer parameter and let $\alpha,\gamma,m,\mu,\nu,a,b,\chi_0,\beta$ be real model parameters. Here $\alpha$ is the logistic exponent, $\gamma$ is the signal production exponent, $m$ is the cell density exponent in the chemotactic flux, $\mu$ is the signal decay rate, $\nu$ is the signal production coefficient, $a$ is the intrinsic growth rate, $b$ is the logistic damping coefficient, $\chi_0$ is the chemotactic sensitivity amplitude, and $\beta$ is the exponent of sensitivity attenuation. Assume $\alpha,\gamma,\mu,\nu>0$, $a\ge 0$, $b>0$, $m\ge 1$, and $\beta\ge 1$. Fix a real reference density $u_\ast>0$. Define the reference signal lower bound $L$ by
--   $$
--   L=\begin{cases}\dfrac{\nu}{\mu}\left(\dfrac{a}{2b}\right)^{\gamma/\alpha},&m=1,\\[4pt]\dfrac{\nu}{\mu}\left[\min\left\{1,\left(\dfrac{a}{2b}\right)^{\max\{1/(m-1),\,1/\alpha\}}\right\}\right]^\gamma,&m>1.\end{cases}
--   $$
--   Let $C_{\alpha,\gamma}$ denote the coefficient factor associated with $\alpha$ and $\gamma$, and let $\chi_{\mathrm{cap}}$ denote the prescribed baseline sensitivity threshold for the model parameters. The result is conditional on $L\ge 0$ and the strict sensitivity restriction
--   $$
--   0<\chi_0<\min\left\{\chi_{\mathrm{cap}},\sqrt{b\,\frac{16\mu(1+L)^{2\beta}}{(2m-1)\nu^2 C_{\alpha,\gamma}u_\ast^{2\gamma-\alpha+2m-2}}}\right\}.
--   $$
--   Under these assumptions there exists a real signal floor $\ell$ such that
--   $$
--   \ell\ge 0,\qquad (\ell\le 0\ \text{or}\ \ell<L),\qquad b-\frac{\chi_0^2\nu^2(2m-1)C_{\alpha,\gamma}u_\ast^{2\gamma-\alpha+2m-2}}{16\mu(1+\ell)^{2\beta}}>0.
--   $$
--
--   The result selects a floor at which the exact entropy production coefficient is strictly positive. The admissibility condition permits the zero floor even when $L=0$, whereas any positive floor must be strictly below $L$. No spatial domain or boundary condition is imposed in this coefficient statement.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMEntropyStrong2Global.lean, lines 325-459, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b5.hex_39.Def_Chemotaxis_Paper3_IntervalDomainMEntropyStrong2Global
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1

theorem Chemotaxis.Paper3.strong2MFloorCoefficient_exists_floor
    (p : CM2Params) {uStar : ℝ}
    (hb : 0 < p.b) (hm : 1 ≤ p.m) (hβ : 1 ≤ p.β)
    (huStar : 0 < uStar)
    (hvAB : 0 ≤ vABLowerFormula p)
    (hχpos : 0 < p.χ₀)
    (hχ : p.χ₀ < chiStrong2Formula p uStar) :
    ∃ floor, 0 ≤ floor ∧ (floor ≤ 0 ∨ floor < vABLowerFormula p) ∧
      0 < strong2MFloorCoefficient p uStar floor := by sorry
