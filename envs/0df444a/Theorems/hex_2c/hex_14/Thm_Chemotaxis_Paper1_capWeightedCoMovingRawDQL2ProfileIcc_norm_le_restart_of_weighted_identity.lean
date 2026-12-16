-- Prove2me | Theorems.hex_2c.hex_14.Thm_Chemotaxis_Paper1_capWeightedCoMovingRawDQL2ProfileIcc_norm_le_restart_of_weighted_identity
-- name    : Chemotaxis.Paper1.capWeightedCoMovingRawDQL2ProfileIcc_norm_le_restart_of_weighted_identity
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:25:01.773525+00:00
-- url     : https://prove2.me/theorems/2c14a0f6-c828-5114-adf1-255074198248
-- title:
--   Conditional restart estimate for a cap-weighted difference quotient in a moving frame
-- statement:
--   Let $p=(m,\alpha,\gamma,\chi)$ be the chemotaxis parameters, where $m,\alpha,\gamma\ge 1$ are the mobility, logistic and elliptic source exponents and $\chi\in\mathbb R$ is the chemotactic coefficient. Let $M,T,B,D,X_0,F\ge 0$, $0\le\eta<1$, $R,c\in\mathbb R$, $0<|h|\le 1$ and $0\le a<r\le T$. Here $M$ is the population bound, $T$ is the time horizon, $B$ and $D$ are reference-profile quotient bounds, $X_0$ and $F$ are energy bounds, $\eta$ and $R$ are the weight parameters, $c$ is the frame speed, $h$ is the spatial increment, and $a$ and $r$ are the restart and observation times.
--
--   Let $U$ be a continuous trajectory on $[0,T]$ in the supremum norm on bounded uniformly continuous real functions on $\mathbb R$, with $0\le U(s,x)\le M$ for every $s\in[0,T]$ and $x\in\mathbb R$. Let $W$ be a bounded uniformly continuous reference profile with $0<W(x)\le M$ for every $x\in\mathbb R$. For a spatial function $f$, write $\delta_h f(x)=(f(x+h)-f(x))/h$ and $Qf=\eta f+\delta_h f$. Assume that for every $x\in\mathbb R$ and every $\theta\in[0,1]$,
--   $$
--   |\delta_h W(x)|\le D,\qquad |\delta_h W(x)|\le B\bigl(\theta W(x+h)+(1-\theta)W(x)\bigr).
--   $$
--   Set $w(x)=e^{2\eta x}/(1+e^{2\eta(x-R)})$ and $v_s(x)=U(s,x+cs)-W(x)$. For each $s\in[0,r]$, assume that $w|v_s|^2$ and $w|Qv_s|^2$ are Lebesgue integrable on $\mathbb R$, with integrals at most $F^2$ and $X_0^2$, respectively. Write $P(s)$ for the real $L^2(\mathbb R)$ profile represented by $\sqrt w\,Qv_s$, and $\|\cdot\|_2$ for its Lebesgue norm. The trajectory and the weighted profile are held constant beyond their respective time endpoints.
--
--   The estimate is conditional on a pointwise weighted restart identity. For a time lag $q$, let $S_c(q)$ be whole-line heat propagation for the shifted generator $\partial_x^2-1$, evaluated at $x+cq$, and let $J_c(q)$ be its spatial gradient. For a population profile $f$, let $V_f$ be the bounded whole-line solution of $V_f-V_f''=f^\gamma$, let $\mathcal F(f)=f^m V_f'$ be its flux, and let $\mathcal R(f)$ be $f$ plus its logistic source. Define $f_s(x)=U(s,x+cs)$, $A_s=\mathcal F(f_s)-\mathcal F(W)$ and $E_s=\mathcal R(f_s)-\mathcal R(W)$. Assume for every $x\in\mathbb R$ that
--   $$
--   \sqrt{w(x)}\,Qv_r(x)=\sqrt{w(x)}\,[S_c(r-a)Qv_a](x)-\chi\int_a^r\sqrt{w(x)}\,[J_c(r-s)QA_s](x)\,ds+\int_a^r\sqrt{w(x)}\,[S_c(r-s)QE_s](x)\,ds.
--   $$
--   Let $G$ be the cap-weighted heat growth bound for $(\eta,c,T)$. Denote the squared coefficients of the raw-quotient and value contributions to the flux estimate by $K_1(p,M,\eta)$ and $K_2(p,M,B,D,\eta,h)$, respectively, and their counterparts for the shifted reaction estimate by $L_1(p,M)$ and $L_2(p,M,\eta,D)$. For a positive lag $q$ and a raw-quotient norm $X$, write
--   $$
--   \begin{aligned}
--   H(q)&=2G\eta+2G\frac{2}{\sqrt{4\pi}}q^{-1/2},\\
--   \Phi(q,X)&=H(q)\bigl(\sqrt{K_1}\,X+\sqrt{K_2}\,F\bigr),\\
--   \Psi(X)&=2G\bigl(\sqrt{L_1}\,X+\sqrt{L_2}\,F\bigr).
--   \end{aligned}
--   $$
--   The conditional estimate is
--   $$
--   \|P(r)\|_2\le \bigl(2G\eta+e^\eta H(r-a)\bigr)F+|\chi|\int_a^r\Phi(r-s,\|P(s)\|_2)\,ds+\int_a^r\Psi(\|P(s)\|_2)\,ds.
--   $$
--   The time integrals are unaffected by the value assigned to the positive-lag formula at $s=r$.
--
--   This estimate bounds the terminal weighted quotient norm by a homogeneous contribution controlled by the value energy and by separate flux and shifted reaction contributions involving the quotient norm over the restart interval.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityRawDQPDEOneStep.lean, lines 125-440, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_b1.hex_fe.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQIccProfile
import Definitions.hex_c6.hex_06.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQPDEOneStep
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval RealInnerProductSpace
open Chemotaxis

theorem Chemotaxis.Paper1.capWeightedCoMovingRawDQL2ProfileIcc_norm_le_restart_of_weighted_identity
    (p : CMParams) {M T Brel DU eta R c h a r X0 F : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    (hh : h ≠ 0) (habs : |h| ≤ 1)
    (ha0 : 0 ≤ a) (har : a < r) (hrT : r ≤ T)
    (hX0 : 0 ≤ X0) (hF : 0 ≤ F)
    (Traj : WholeLineBUCTrajectory T)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (Traj z).1 x ∈ Set.Icc (0 : ℝ) M)
    (W : WholeLineBUC)
    (hWmem : ∀ x, W.1 x ∈ Set.Icc (0 : ℝ) M)
    (hWpos : ∀ x, 0 < W.1 x)
    (hbase : ∀ x, |(W.1 (x + h) - W.1 x) / h| ≤ DU)
    (hrelative : ∀ x, ∀ theta ∈ Set.Icc (0 : ℝ) 1,
      |(W.1 (x + h) - W.1 x) / h| ≤
        Brel * (theta * W.1 (x + h) + (1 - theta) * W.1 x))
    (hvalue : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2))
    (hraw : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2))
    (hraw_energy : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
            W.1 x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2) ≤ X0 ^ 2)
    (hvalue_energy : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s) -
          W.1 x| ^ 2) ≤ F ^ 2)
    (hidentity : ∀ x,
      capWeightSqrt eta R x *
          rawSpatialDifferenceQuotient eta h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj r).1 (y + c * r) -
              W.1 y) x =
        capWeightSqrt eta R x *
          movingFrameHeatOp c (r - a)
            (rawSpatialDifferenceQuotient eta h (fun y =>
              (wholeLineBUCTrajectoryExtend hT Traj a).1 (y + c * a) -
                W.1 y)) x +
        (-p.χ) * (∫ s in a..r,
          capWeightSqrt eta R x *
            movingFrameHeatGradOp c (r - s)
              (rawSpatialDifferenceQuotient eta h (fun y =>
                wholeLineCauchyCoMovingFluxSource p c hM hT Traj s y -
                  wholeLineChemotaxisFlux p W.1 y)) x) +
        ∫ s in a..r,
          capWeightSqrt eta R x *
            movingFrameHeatOp c (r - s)
              (rawSpatialDifferenceQuotient eta h (fun y =>
                wholeLineCauchyCoMovingReactionSource p c hM hT Traj s y -
                  wholeLineCauchyShiftedReaction p W.1 y)) x) :
    let hr0 : 0 ≤ r := ha0.trans har.le
    let hraw' : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x : ℝ =>
        capWeight eta R x *
          |rawSpatialDifferenceQuotient eta h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2) volume := by
      intro s hs
      simpa only [rawSpatialDifferenceQuotient] using hraw s hs
    let hP2 := capWeightedCoMovingRawDQBUCHistoryIcc_sq_integrable
      hT hr0 eta R c h heta0 Traj W hraw'
    let P := capWeightedCoMovingRawDQL2ProfileIcc
      hT hr0 eta R c h heta0 Traj W hP2
    ‖P r‖ ≤ rawDQHomogeneousMajorant eta c T (r - a) F +
      |p.χ| * (∫ s in a..r,
        rawDQFluxMajorant p M Brel DU eta c T h ‖P s‖ F (r - s)) +
      ∫ s in a..r,
        rawDQReactionMajorant p M DU eta c T ‖P s‖ F := by sorry
