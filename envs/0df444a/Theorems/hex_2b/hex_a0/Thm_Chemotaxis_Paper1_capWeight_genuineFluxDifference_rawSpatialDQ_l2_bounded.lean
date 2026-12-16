-- Prove2me | Theorems.hex_2b.hex_a0.Thm_Chemotaxis_Paper1_capWeight_genuineFluxDifference_rawSpatialDQ_l2_bounded
-- name    : Chemotaxis.Paper1.capWeight_genuineFluxDifference_rawSpatialDQ_l2_bounded
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:13:54.123565+00:00
-- url     : https://prove2.me/theorems/2ba06fce-10a8-5fa7-b16c-4cd499168ef4
-- title:
--   Conditional weighted difference quotient estimate for the chemotaxis flux
-- statement:
--   Let $p=(m,\alpha,\gamma,\chi)$ be the real chemotaxis parameter tuple with flux exponent $m\ge1$, logistic exponent $\alpha\ge1$, elliptic source exponent $\gamma\ge1$, and sensitivity $\chi$. Let $M,B_{\rm rel},D_U,\eta,R,h\in\mathbb R$ with $M,B_{\rm rel},D_U\ge0$, $0\le\eta<1$, and $h\ne0$. Let $u$ and $U$ be continuous bounded real functions on $\mathbb R$ taking values in $[0,M]$ everywhere, with $U(x)>0$ for every $x$. For a real profile $f$ define $\delta_h f(x)=(f(x+h)-f(x))/h$ and $Qf=\eta f+\delta_h f$. At every $x\in\mathbb R$ assume $|\delta_h U(x)|\le D_U$ and, for every $\theta\in[0,1]$, assume $|\delta_h U(x)|\le B_{\rm rel}[\theta U(x+h)+(1-\theta)U(x)]$. Thus $D_U$ is an absolute quotient bound and $B_{\rm rel}$ is a bound relative to each interpolated value. Put $W=u-U$ and $J=u^m(\mathcal E_p[u])'-U^m(\mathcal E_p[U])'$, where $\mathcal E_p[f]$ is the bounded response on the line solving $-\mathcal E_p[f]''+\mathcal E_p[f]=f^\gamma$ and primes denote spatial derivatives. Write $w(x)=e^{2\eta x}/(1+e^{2\eta(x-R)})$ for the capped exponential weight with rate $\eta$ and cap location $R$. The result is conditional on Lebesgue integrability of both $w|W|^2$ and $w|QW|^2$.
--
--   Let $A$ and $C$ be the coefficients of the quotient energy and value energy in the corresponding estimate for $\delta_hJ$ in terms of $\delta_hW$ and $W$, and let $L$ be the coefficient for the weighted flux value energy in terms of the perturbation value energy. Their parameter dependencies are $A=A(p,M,\eta)$, $C=C(p,M,B_{\rm rel},D_U,\eta,h)$, and $L=L(p,M,\eta)$.
--
--   1. The weighted flux quotient square $w|QJ|^2$ is integrable.
--   2. Its integral satisfies
--   $$
--   \int_{\mathbb R}w|QJ|^2\,dx
--   \le 4A\int_{\mathbb R}w|QW|^2\,dx
--    +(4A\eta^2+2C+2\eta^2 L)\int_{\mathbb R}w|W|^2\,dx.
--   $$
--
--   The result estimates the weighted quotient of the physical flux difference by the corresponding quotient energy and the value energy of the population perturbation.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityMatchedSourceDQ.lean, lines 129-271, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b8.hex_1b.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityMatchedSourceDQ
import Definitions.hex_0e.hex_c6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularitySpatialDifference
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Set
open Chemotaxis

theorem Chemotaxis.Paper1.capWeight_genuineFluxDifference_rawSpatialDQ_l2_bounded
    (p : CMParams) {M Brel DU eta R h : ℝ}
    (hM : 0 ≤ M) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1) (hh : h ≠ 0)
    {u U : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hU : IsCUnifBdd U)
    (hu_mem : ∀ x, u x ∈ Set.Icc (0 : ℝ) M)
    (hU_mem : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hUpos : ∀ x, 0 < U x)
    (hbase : ∀ x, |(U (x + h) - U x) / h| ≤ DU)
    (hrelative : ∀ x, ∀ tau ∈ Set.Icc (0 : ℝ) 1,
      |(U (x + h) - U x) / h| ≤
        Brel * (tau * U (x + h) + (1 - tau) * U x))
    (hW : Integrable (fun x => capWeight eta R x * |u x - U x| ^ 2))
    (hraw : Integrable (fun x => capWeight eta R x *
      |eta * (u x - U x) +
        spatialDifferenceQuotient h (fun y => u y - U y) x| ^ 2)) :
    let F := fun y => wholeLineChemotaxisFlux p u y -
      wholeLineChemotaxisFlux p U y
    Integrable (fun x => capWeight eta R x *
        |eta * F x + spatialDifferenceQuotient h F x| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
          |eta * F x + spatialDifferenceQuotient h F x| ^ 2) ≤
        matchedFluxRawQSquareConstant p M eta *
          (∫ x : ℝ, capWeight eta R x *
            |eta * (u x - U x) +
              spatialDifferenceQuotient h (fun y => u y - U y) x| ^ 2) +
        matchedFluxRawWSquareConstant p M Brel DU eta h *
          ∫ x : ℝ, capWeight eta R x * |u x - U x| ^ 2 := by sorry
