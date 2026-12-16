-- Prove2me | Theorems.hex_20.hex_bc.Thm_Chemotaxis_Paper1_exists_chiPos_supercritical_rectangle_round_targets
-- name    : Chemotaxis.Paper1.exists_chiPos_supercritical_rectangle_round_targets
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:18:20.451886+00:00
-- url     : https://prove2.me/theorems/20bc2b44-4b83-588f-b840-e6f738407604
-- title:
--   Conditional existence of supercritical rectangle round targets with a floor reserve
-- statement:
--   Let $p=(m,\alpha,\gamma,\chi)$ be the real parameter tuple for the parabolic–elliptic chemotaxis system. The exponent $m$ enters the chemotactic factor, $\alpha$ is the exponent in the equilibrium reaction term, $\gamma$ is the exponent in the elliptic source, and $\chi$ is the chemotactic sensitivity. Assume $m,\alpha,\gamma\ge 1$, $0<\chi<1/2$, and the supercritical inequality $m+\gamma-1<\alpha$. For any real lower and upper rectangle levels $\ell$ and $M$ with $0<\ell<1<M$ and $M^\alpha<2$, and any real round parameter $\delta>0$, impose the additional conditions of strictly positive floor and ceiling equilibrium margins.
--
--   For a real evaluation level $x$, write the floor and ceiling residuals as
--   $$
--   F_M(x)=1-x^\alpha-\chi x^{m-1}(M^\gamma-x^\gamma),\qquad G_\ell(x)=x^\alpha-1-\chi x^{m-1}(x^\gamma-\ell^\gamma).
--   $$
--   The floor residual uses the elliptic upper bound $M^\gamma$ and the ceiling residual uses the elliptic lower bound $\ell^\gamma$. The required strict margins are $F_M(\ell)>0$ and $G_\ell(M)>0$.
--
--   Under these conditions, let $\mathcal R(p,\ell,M,\delta)$ denote the family of ordinary rectangle round targets. For a target $r$ in that family, let $a(r)$ be its lower target and $b(r)$ its unadjusted lower target. Write $T(p)$ for the supercritical floor threshold and $S(p,M)$ for the supercritical floor reserve. The conditional conclusion is
--   $$
--   \exists r\in\mathcal R(p,\ell,M,\delta)\quad T(p)<a(r)\quad\text{and}\quad F_M(b(r))<S(p,M).
--   $$
--   The same target therefore satisfies both requirements.
--   1. Its lower target lies strictly above the supercritical floor threshold.
--   2. The floor residual at its unadjusted lower target lies strictly below the supercritical floor reserve.
--
--   The result supplies ordinary rectangle round targets together with the threshold and reserve bounds needed to handle the nonmonotone part of the floor residual below the threshold.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosSupercriticalRectangle.lean, lines 496-617, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_84.hex_db.Def_Chemotaxis_Paper1_WholeLineChiPosSupercriticalRectangle
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real Function
open Chemotaxis

theorem Chemotaxis.Paper1.exists_chiPos_supercritical_rectangle_round_targets
    {p : CMParams} (hχ : 0 < p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    {ell M δ : ℝ}
    (hell : 0 < ell) (hell1 : ell < 1) (h1M : 1 < M)
    (hMα : M ^ p.α < 2)
    (hfloorMargin : 0 < chiPosFloorGap p M ell)
    (hceilingMargin : 0 < chiPosCeilingGap p ell M)
    (hδ : 0 < δ) :
    Nonempty (ChiPosSupercriticalRectangleRoundTargets p ell M δ) := by sorry
