-- Prove2me | Theorems.hex_39.hex_6b.Thm_RSInt_rs_identity_re_gt_two
-- name    : RSInt.rs_identity_re_gt_two
-- status  : Proved
-- author  : @Johan Mercedes
-- created : 2026-10-28T06:27:08.466489+00:00
-- url     : https://prove2.me/theorems/396bfa88-0e83-4411-95ac-2cf40f9c228c
-- title:
--   Riemann contour identity in a right half-plane
-- statement:
--   Let $s\in\mathbb C$ satisfy $\operatorname{Re}s>2$ and $1+e^{\pi is}\ne0$,
--   and let $0<c<1$ be real. Put $D(z)=e^{\pi iz}-e^{-\pi iz}$,
--   $G(z)=e^{\pi iz^2}/D(z)$, $H(z)=e^{-\pi iz^2}/D(z)$,
--   $\chi(s)=\pi^{s-1/2}\Gamma((1-s)/2)/\Gamma(s/2)$, and
--   $L_{\pm}(c,F)=\int_{\mathbb R}F(c+v(1\pm i))(1\pm i)\,dv$.
--   Using the principal complex power and the formal reciprocal convention,
--
--   $$\zeta(s)=-L_+(c,z\mapsto G(z)z^{-s})
--   +\chi(s)L_-(c,z\mapsto H(z)z^{s-1}).$$
--
--   This is the initial-domain form of the Riemann contour identity.
-- source:
--   https://github.com/DrMurphyIsIn/Arda/blob/af4fde8972eb6d4e78c7d9a95933b18b81adf52d/telperion/examples/zeta_reflection/lean/RS_B2.lean#L64-L86

import Definitions.hex_7b.hex_b2.Def_ArdaRH65K_RS_B2
import Definitions.hex_6f.hex_a3.Def_ArdaRH65K_RS_Entire
import Definitions.hex_a3.hex_b6.Def_ArdaRH65K_RS_Fold
import Definitions.hex_ef.hex_bd.Def_ArdaRH65K_RS_Kernel
import Definitions.hex_17.hex_42.Def_ArdaRH65K_RS_Mellin
import Definitions.hex_e7.hex_0f.Def_ArdaRH65K_RS_Strip
import Mathlib
import Theorems.hex_25.hex_49.Thm_RSInt_integral_bose
import Theorems.hex_b0.hex_ba.Thm_RSInt_lineDn_zero_eq
import Theorems.hex_ee.hex_90.Thm_RSInt_lineDn_zero_fold
import Theorems.hex_7d.hex_50.Thm_RSInt_mellin_step
import Theorems.hex_55.hex_83.Thm_RSInt_rsChi_mul_Gamma_cos
import Theorems.hex_9b.hex_0c.Thm_RSInt_rsK_split
/-  RS_B2.lean -- lane RS, ANDURIL brick B2: RIEMANN'S INTEGRAL REPRESENTATION OF zeta(s) for
    general complex s, with the residue bookkeeping (the exact Riemann-Siegel formula).
    Mathlib-only (imports `RS_Entire`).

    ## The headline (`riemann_siegel_integral`)

    For every complex s that is not an odd positive integer (s ∉ {1, 3, 5, ...}), all N, M ∈ ℕ and
    every c1 ∈ (N, N+1), c2 ∈ (M, M+1):

      zeta(s) = sum_{n=1}^{N} n^(-s) + chi(s) sum_{m=1}^{M} m^(s-1)
                - lineUp c1 (x |-> rsG x x^(-s)) + chi(s) lineDn c2 (x |-> rsH x x^(s-1)),

      rsG x = e^{i pi x^2}/(e^{i pi x} - e^{-i pi x}),  rsH x = e^{-i pi x^2}/(e^{i pi x} - e^{-i pi x}),
      chi(s) = pi^(s-1/2) Gamma((1-s)/2) / Gamma(s/2),
      lineUp c F = int F(c + v(1+i))(1+i) dv,   lineDn c F = int F(c + v(1-i))(1-i) dv.

    This is Riemann's integral (Siegel 1932; Edwards ch. 7; Titchmarsh 2.10) in exactly the form
    used for the Riemann-Siegel saddle-point analysis: the remainder integrals run along the
    steepest-descent directions of e^{+-i pi x^2} and may cross the real axis anywhere in the gap.
    (At s = 3, 5, ... Mathlib's Gamma((1-s)/2) takes the junk value 0 at its pole, so those points
    are excluded; s = 1 is the pole of zeta.)

    ## How it is proved (no residue theorem, no Hankel contour)

      1. N = M = 0, Re s > 2 (`rs_identity_re_gt_two`): the Mellin identity (RS_Mellin: Fubini with
         the complex Gamma integral, the Mordell closed form, the Bose integral = Gamma zeta) and the
         folding of the chi-side line (RS_Fold), assembled with the Gamma identity for chi.
      2. All s ∉ {1,3,5,...} (`rs_identity`): identity theorem on the connected open set
         ℂ \ {1,3,5,...}; both sides are holomorphic there (RS_Entire).
      3. General N, M (`lineUp_book`, `lineDn_book`): induction, crossing one pole at a time
         (`lineUp_cross`, `lineDn_cross` in RS_Kernel).

    ## Critical line (`completedRiemannZeta_eq_rs`, `completed_re_eq_rs_cos`)

    For s = 1/2 + it and c ∈ (N, N+1), with S = sum_{n<=N} n^(-s) and R = -lineUp c (rsG x^(-s)):
        completedRiemannZeta s = 2 Re( Gammaℝ(s) (S + R) )        (a real number),
    and, whenever Gammaℝ(s) = M e^{i phi} with M > 0 (the island's polar form),
        Re completedRiemannZeta(s) = 2M ( sum_{n<=N} n^(-1/2) cos(phi - t log n) + Re(e^{i phi} R) ).
    So Z(t) = 2 sum n^(-1/2) cos(theta - t log n) + 2 Re(e^{i theta} R_N(t)) EXACTLY: the only
    analytic input left for sign certification is a bound on the remainder R_N(t) (brick B3).

    conjecture1_proved = False.  An exact integral identity for zeta; nothing here bears on RH.
-/


open Complex MeasureTheory Filter Topology Set
open scoped Real ComplexConjugate

noncomputable section

section
namespace RSInt
end RSInt
open RSInt

/-! ## 1. The identity for Re s > 2 -/

theorem RSInt.rs_identity_re_gt_two {s : ℂ} (hs : 2 < s.re) (h : 1 + cexp (↑π * I * s) ≠ 0)
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    riemannZeta s = -lineUp c (fun x => rsG x * x ^ (-s)) +
      rsChi s * lineDn c (fun x => rsH x * x ^ (s - 1)) := by sorry
