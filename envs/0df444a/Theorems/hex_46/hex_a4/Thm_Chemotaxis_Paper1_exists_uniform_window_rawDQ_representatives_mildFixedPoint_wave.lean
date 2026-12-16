-- Prove2me | Theorems.hex_46.hex_a4.Thm_Chemotaxis_Paper1_exists_uniform_window_rawDQ_representatives_mildFixedPoint_wave
-- name    : Chemotaxis.Paper1.exists_uniform_window_rawDQ_representatives_mildFixedPoint_wave
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:24:48.920722+00:00
-- url     : https://prove2.me/theorems/46a4af20-a371-5bcc-b9b6-1eb892770741
-- title:
--   Conditional uniform bounds for capped difference quotients of a traveling wave perturbation
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ be the real exponents for population sensitivity, logistic damping and signal production, respectively, and let $\chi\in\mathbb R$ be the chemotactic coefficient. All spatial variables range over $\mathbb R$. Let $M,T\ge 0$, $0<a\le b\le T$ and $0<\eta<1$, where $M$ is a population bound, $T$ is the time horizon, $[a,b]$ is the observation window and $\eta$ is the exponential weight parameter.
--
--   For bounded uniformly continuous initial population $u_0$, let $u(t,x)$ be the population trajectory given by the fixed point of the globally truncated whole-line mild map on $[0,T]$, with initial value $u_0$. Assume that its contraction coefficient in the supremum norm satisfies
--   $$
--   |\chi|\frac{2}{\sqrt{4\pi}}L_J(2\sqrt T)+(1+L_R)T<1,
--   $$
--   where $L_J$ and $L_R$ are the flux and logistic reaction Lipschitz constants used for truncation at $M$, and $\pi$ is the circle constant. Assume $0\le u(t,x)\le M$ for every $t\in[0,T]$ and every $x$.
--
--   Let $U,V$ be the population and signal profiles of a wave of speed $c>0$. With primes denoting spatial derivatives and $J=U^mV'$ denoting the wave flux, the profiles satisfy
--   $$
--   U''+cU'-\chi J'+U(1-U^\alpha)=0,\qquad V''-V+U^\gamma=0.
--   $$
--   The pair $(U,V)$ tends to $(1,1)$ at $-\infty$ and to $(0,0)$ at $+\infty$. Write $M_\chi=1$ when $\chi\le0$ and $M_\chi=(1/(1-\chi))^{1/\alpha}$ when $\chi>0$. Assume $M_\chi\le M$ and $0<U(x)\le\min\{M_\chi,e^{-\kappa(c)x}\}$ for every $x$, where $\kappa(c)$ is the wave tail rate. Assume that $U$ is continuous and differentiable, that $U'$ is continuous and differentiable and tends to zero at both spatial infinities, and that $V$ and $V'$ are differentiable. Assume also that $V\ge0$ and that each of $|V|$ and $|V'|$ is bounded by $M_\chi^\gamma$.
--
--   Let $B_{\log},D,D_J,B\ge0$ and let $E,K_J$ be real bounds. Assume pointwise that $|U'/U|\le B_{\log}$, $|U'|\le D$ and $|U''|\le E$, with $U''$ continuous. Assume that $J$ is differentiable with continuous derivative and satisfies $|J|\le K_J$ and $|J'|\le D_J$. The shifted reaction $S=U+U(1-U^\alpha)$, associated with the spatial generator $\partial_{xx}-1$, is assumed continuous with $|S|\le B$. For every $q>0$ and every $x$, assume the moving-frame heat gradient of $J$ at $x$, evaluated at positive elapsed time $r$ as $\partial_x(e^{r\partial_{xx}}J)(x+cr)$, is Lebesgue integrable in $r$ on $[0,q]$. Here $e^{r\partial_{xx}}$ denotes the whole-line heat semigroup.
--
--   For $s\in[0,T]$, set $f_s(x)=u(s,x+cs)-U(x)$. Assume that for some $F\ge0$ and every $s\in[0,T]$, the function $e^{2\eta x}|f_s(x)|^2$ is Lebesgue integrable and its integral over $\mathbb R$ is at most $F^2$.
--
--   Under these assumptions there is a single $C\ge0$ such that for every $\tau\in[a,b]$ and every pair of nonnegative integers $N,n$, there is a real $Z\in L^2(\mathbb R)$ satisfying
--   $$
--   Z(x)=\sqrt{w_{\eta,N}(x)}\left(\eta f_\tau(x)+\frac{f_\tau(x+h_n)-f_\tau(x)}{h_n}\right)\quad\text{for almost every }x,\qquad \|Z\|_{L^2(\mathbb R)}\le C,\qquad h_n=\frac{1}{n+1}.
--   $$
--   Here $w_{\eta,N}$ is the capped exponential weight with parameter $\eta$ and cap location $N$. The norm and the almost-everywhere equality use Lebesgue measure.
--
--   The result supplies square-integrable representatives of the capped raw quotients with a bound independent of the observation time, the cap location and the discrete step size. It does not assert convergence of the quotients or identify a limiting derivative.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityGradientWindowBudget.lean, lines 22-302, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Definitions.hex_31.hex_30.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityCap
import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_a3.hex_83.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQIdentity
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Definitions.hex_df.hex_7e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityTime
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
open Chemotaxis

theorem Chemotaxis.Paper1.exists_uniform_window_rawDQ_representatives_mildFixedPoint_wave
    (p : CMParams)
    {M T a b Blog eta c F D E Kflux FD B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    (hBlog : 0 ≤ Blog) (heta : 0 < eta) (heta_one : eta < 1)
    (hF : 0 ≤ F)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hMChi : MChi p ≤ M)
    (hlog : ∀ y, |deriv Uw y / Uw y| ≤ Blog)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 q)
    (hfull : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
              (x + c * s) - Uw x| ^ 2) ∧
      (∫ x : ℝ, Real.exp (2 * eta * x) *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
              (x + c * s) - Uw x| ^ 2) ≤ F ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ tau ∈ Set.Icc a b, ∀ N n : ℕ,
      ∃ Z : WholeLineRealL2,
        ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
          capWeightSqrt eta (N : ℝ) x *
            rawSpatialDifferenceQuotient eta ((1 : ℝ) / (n + 1))
              (fun y =>
                (wholeLineBUCTrajectoryExtend hT
                  (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall)
                    tau).1 (y + c * tau) - Uw y) x) ∧
        ‖Z‖ ≤ C := by sorry
