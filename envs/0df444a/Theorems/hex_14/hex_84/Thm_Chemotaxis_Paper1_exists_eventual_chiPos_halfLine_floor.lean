-- Prove2me | Theorems.hex_14.hex_84.Thm_Chemotaxis_Paper1_exists_eventual_chiPos_halfLine_floor
-- name    : Chemotaxis.Paper1.exists_eventual_chiPos_halfLine_floor
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:21.162341+00:00
-- url     : https://prove2.me/theorems/14847596-f425-55a3-9e07-899be8749694
-- title:
--   Conditional eventual lower bound on a buffered moving left half-line
-- statement:
--   Consider the global whole-line Cauchy density $u(t,x)$ for the parabolic–elliptic chemotaxis system, where $t$ is time and $x\in\mathbb R$ is the laboratory coordinate. The chemotactic mobility exponent $m$, logistic exponent $\alpha$, and signal production exponent $\gamma$ are real and at least one. The sensitivity $\chi$ satisfies $0<\chi<1$ and $\alpha=m+\gamma-1$, which is the critical positive-sensitivity case of the Cauchy ceiling regime. The initial density $u_0$ is bounded, uniformly continuous, and nonnegative on $\mathbb R$. It is bounded below by some positive constant for all sufficiently negative $x$. For a real speed $c$, write $w(t,z)=u(t,z+ct)$ for the density at moving coordinate $z$.
--
--   Assume an existing rectangle with lower bound $\ell$, upper bound $M$, start time $t_0$, and right endpoint $b$. It has $0<\ell<1<M$, strictly positive floor and ceiling residuals, and $\ell\le w(t,z)\le M$ for every $t\ge t_0$ and every $z\le b$. At a proposed floor $a$ with density ceiling $H$, the floor residual is $F(H,a)=1-a^\alpha-\chi a^{m-1}(H^\gamma-a^\gamma)$. The ceiling residual at a proposed ceiling $a$ with density floor $h$ is $C(h,a)=a^\alpha-1-\chi a^{m-1}(a^\gamma-h^\gamma)$. Thus the existing residuals are $F(M,\ell)$ and $C(\ell,M)$.
--
--   The result is conditional on a real global ceiling $G\ge0$ with $M\le G$ and $u(t,x)\le G$ for every $t\ge0$ and $x\in\mathbb R$. Choose a real endpoint $d$, a buffer width $R\ge0$ with $d+R\le b$, and a real buffer onset time $T_b$. Assume admissible rectangle targets based on $\ell$ and $M$ at tolerance $\delta/2$, where $\delta$ is real. The finite floor and ceiling targets $L$ and $A$ satisfy $L<1<A$, $0<F(M,L)\le\delta/2$, and $0<C(L,A)\le\delta/2$. The auxiliary floor and ceiling levels $L_*$ and $A_*$ satisfy $L_*<1<A_*$, with strictly positive unbuffered floor rate for the data $M,\ell,L_*$ and strictly positive unbuffered ceiling rate for the data $L,A_*,M$. For every $t\ge T_b$ and every $z\in[d,d+R]$, assume $L_*<w(t,z)<A_*$. Finally, assume the strict tail estimate $\chi L_*^{m-1}(e^{-R}/2)G^\gamma<F(M,L_*)$.
--
--   There exists a real time $t_1>0$ with $t_1\ge t_0$ and $t_1\ge T_b$ such that
--   $$
--   w(t,z)\ge L\qquad\text{for every }t\ge t_1\text{ and every }z\le d.
--   $$
--
--   The result supplies the lower-bound part of a half-line rectangle update. The buffer and tail hypotheses permit the new floor to hold uniformly to the left of the new endpoint without asserting an updated ceiling there.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosHalfLineSuccessor.lean, lines 374-513, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d4.hex_92.Def_Chemotaxis_Paper1_WholeLineCauchyGlobalGluing
import Definitions.hex_b9.hex_6c.Def_Chemotaxis_Paper1_WholeLineChiPosHalfLineRectangle
import Definitions.hex_1b.hex_cb.Def_Chemotaxis_Paper1_WholeLineChiPosHalfLineTargets
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem Chemotaxis.Paper1.exists_eventual_chiPos_halfLine_floor
    (p : CMParams) (hchi : 0 < p.χ) (hchi_lt : p.χ < 1)
    (hcritical : p.α = p.m + p.γ - 1)
    (hceiling : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1) (c : ℝ)
    {G delta R cut Tbuf : ℝ}
    (old : ChiPosHalfLineRectangle p c
      (wholeLineCauchyGlobalU p u₀))
    (hG : 0 ≤ G) (hMG : old.M ≤ G)
    (hglobal : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x,
      wholeLineCauchyGlobalU p u₀ t x ≤ G)
    (hR : 0 ≤ R) (hcutR_old : cut + R ≤ old.cut)
    (targets : ChiPosHalfLineRoundTargets p old.ell old.M delta)
    (hbuffer : ∀ t, Tbuf ≤ t → ∀ z ∈ Set.Icc cut (cut + R),
      coMovingPath c (wholeLineCauchyGlobalU p u₀) t z ∈
        Set.Ioo targets.Lraw targets.Araw)
    (htail : p.χ * targets.Lraw ^ (p.m - 1) *
        (Real.exp (-R) / 2) * G ^ p.γ <
      chiPosFloorGap p old.M targets.Lraw) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ old.start ≤ t₁ ∧ Tbuf ≤ t₁ ∧
      ∀ t, t₁ ≤ t → ∀ z, z ≤ cut →
        targets.L ≤
          coMovingPath c (wholeLineCauchyGlobalU p u₀) t z := by sorry
