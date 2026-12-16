-- Prove2me | Theorems.hex_2b.hex_32.Thm_Chemotaxis_Paper3_weightedPerturbationCoeff_sub_norm_le_of_value_uxx_bounds_generalM
-- name    : Chemotaxis.Paper3.weightedPerturbationCoeff_sub_norm_le_of_value_uxx_bounds_generalM
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:04:04.171984+00:00
-- url     : https://prove2.me/theorems/2b329146-bb02-51fa-8936-391198f599df
-- title:
--   Conditional weighted cosine coefficient estimate between two solution slices
-- statement:
--   Let $u$ be the population density and $v$ the chemical concentration of a classical solution on the unit interval $[0,1]$ with time horizon $T>0$. The equations on $(0,T)\times(0,1)$ are $u_r=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, where $r$ denotes time, $x$ denotes position, and subscripts denote partial derivatives. At each positive time below $T$, both outward normal derivatives vanish at $x=0$ and $x=1$, and $u>0$ and $v\ge0$ throughout $[0,1]$. The parameter data consist of a positive integer $N$, which does not enter the interval estimate, real coefficients $\chi_0$, $\mu,\nu>0$, and $a,b\ge0$, and real exponents $m,\alpha,\gamma>0$ and $\beta\ge0$. Here $\chi_0$ scales chemotaxis, $\mu$ and $\nu$ govern chemical removal and production, $a$ and $b$ govern population growth and damping, and $m$, $\alpha$, $\gamma$, and $\beta$ are the flux, damping, production, and sensitivity exponents, respectively. No sign restriction is imposed on $\chi_0$.
--
--   Fix $s,t\in(0,T)$, a real weight exponent $\sigma\le1$, an arbitrary real reference level $u_*$, and a real bound $B\ge0$. The estimate is conditional on the existence of real functions $F_s,F_t$ on $\mathbb R$ that are continuous on $[0,1]$ and agree on $(0,1)$ with the second spatial derivatives of the corresponding population slices extended by zero outside $[0,1]$. Assume that for every $x\in[0,1]$ both $|u(s,x)-u(t,x)|\le B$ and $|F_s(x)-F_t(x)|\le B$. For $r=s,t$, let $c_n(r)$ be the coefficient of $u(r,\cdot)-u_*$ in the unit-interval Neumann cosine mode of index $n=0,1,\ldots$, with mode shape $\cos(n\pi x)$. Write $w_\sigma(n)$ for the square root of the unit-interval fractional-power energy weight at that mode, so that the weighted sequences belong to the space $\ell^2$ of square-summable complex sequences. The estimate in its prescribed cosine normalization and energy weighting is
--
--   $$
--   \bigl\|\bigl(w_\sigma(n)c_n(s)-w_\sigma(n)c_n(t)\bigr)_{n\ge0}\bigr\|_{\ell^2}\le 4B.
--   $$
--
--   The estimate converts simultaneous uniform bounds on the difference of the slices and on the difference of their continuously extended interior curvatures into a bound on the weighted coefficient distance.
-- source:
--   Chemotaxis/Paper3/IntervalDomainStrongTimeNormContinuityGeneralM.lean, lines 69-203, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_01.hex_ee.Def_Chemotaxis_Paper3_IntervalDomainStrongSliceMembershipGeneralM
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalChiNegH1EnergyIdentity
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper3.weightedPerturbationCoeff_sub_norm_le_of_value_uxx_bounds_generalM
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    {T s t sigma uStar B : ℝ} {Fs Ft : ℝ → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hs : s ∈ Set.Ioo (0 : ℝ) T) (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hsigma1 : sigma ≤ 1) (hB : 0 ≤ B)
    (hFsCont : ContinuousOn Fs (Set.Icc (0 : ℝ) 1))
    (hFtCont : ContinuousOn Ft (Set.Icc (0 : ℝ) 1))
    (hFsEq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Fs x = liftDeriv2 u s x)
    (hFtEq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Ft x = liftDeriv2 u t x)
    (huBound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |intervalDomainLift (u s) x - intervalDomainLift (u t) x| ≤ B)
    (huxxBound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |Fs x - Ft x| ≤ B) :
    ‖weightedCoeffToLp 1 sigma
          (intervalDomainPerturbationCosineCoeff uStar (u s))
          (intervalDomainMX2SigmaPerturbation_of_classical_positive
            hsol hs hsigma1) -
        weightedCoeffToLp 1 sigma
          (intervalDomainPerturbationCosineCoeff uStar (u t))
          (intervalDomainMX2SigmaPerturbation_of_classical_positive
            hsol ht hsigma1)‖ ≤ 4 * B := by sorry
