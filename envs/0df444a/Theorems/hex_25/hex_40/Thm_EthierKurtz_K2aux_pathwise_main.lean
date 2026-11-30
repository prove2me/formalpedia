-- Prove2me | Theorems.hex_25.hex_40.Thm_EthierKurtz_K2aux_pathwise_main
-- name    : EthierKurtz.K2aux.pathwise_main
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:31:09.24146+00:00
-- url     : https://prove2.me/theorems/2540056b-8b38-4eed-80f7-e3a0c2f13b34
-- title:
--   Pathwise grid Taylor estimate for the localized generator identity
-- statement:
--   This is a deterministic, pathwise Taylor estimate on a time grid.
--
--   Let $x,y:[0,\infty)\to\mathbb R^d$ and $\alpha:[0,\infty)\to\mathbb R^{d\times d}$ be paths, with $x$ càdlàg, and let $\theta\in[0,\infty]$ with $|x(v)|<r$ for $v<\theta$. Let $s\le t$, $N\ge1$, and $g_k=s+k\frac{t-s}{N}$. Assume:
--
--   1. inside each grid cell before $\theta$, $x$ stays within $\varepsilon$ of $x(g_k)$;
--   2. every squared jump $|x(v)-x(v-)|^2$ with $0<v\le t\wedge\theta$ is at most $J$;
--   3. $f\in C^2$ with $\|Df\|\le C_1$ and $\|D^2f\|\le C_2$, and moduli of continuity $\omega_1$ for $Df$ at scale $\varepsilon$ and $\omega_2$ for $D^2f$ at scale $2\varepsilon$;
--   4. $|b|\le C_b$ and $|a_{ij}|\le C_a$ on $\bar B(0,r)$;
--   5. $|Gf|\le G$, and $Gf=0$ outside $B(0,\rho)$.
--
--   With the grid notation of `EthierKurtz_K2grid` ($x^\theta$, $\Delta Z_k$, $\Delta B_k$, $\Delta A_k$, $\Delta I^{b}_k$, $\Delta I^{a}_k$, $\beta_k$, $\mathrm{martK}_k$), we have
--
--   $$
--   \Big|f(x^\theta_t)-f(x^\theta_s)-\int_s^tGf(x^\theta_u)\,du-\sum_{k<N}\mathrm{martK}_k\Big|
--   \le (t-s)\big(d\omega_1C_b+d^2C_a\omega_2\big)+(t-s)G\,\mathbf 1_{\{\theta<t,\ |x(\theta)|\le\rho\}}
--   $$
--
--   $$
--   \qquad+\sum_{k<N}\Big(\omega_2|\Delta Z_k|^2+C_1\sum_i|\Delta B^i_k-\Delta I^{b,i}_k|+\tfrac{C_2}2\sum_{i,j}|\Delta A^{ij}_k-\Delta I^{a,ij}_k|+\tfrac{C_2}2\big(2d\varepsilon\beta_k+(d+1)\beta_k^2\big)\Big)+N\big(8C_2+\tfrac12C_2d\big)J .
--   $$
--
--   This is the pathwise core of the proof of the localized generator identity: it compares $f(X)$ with a Riemann sum of $Gf$ plus a martingale-type sum.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 7, Theorem 4.1 (proof of the localized generator identity, pp. 354-356)

import Mathlib
import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_46.hex_83.Def_EthierKurtz_expectedStoppedMaxJump
import Definitions.hex_8a.hex_3e.Def_EthierKurtz_diffusionDiscrepancy
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_3e.hex_bb.Def_EthierKurtz_K2grid

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

theorem pathwise_main {d : ℕ} (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ha : Continuous a)
    (hb : Continuous b) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f)
    (x y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (α : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ)
    (hxr : ∀ t, ContinuousWithinAt x (Set.Ici t) t)
    (hxl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a))
    (θ : WithTop ℝ≥0) (r : ℝ) (hxθ : ∀ v : ℝ≥0, (v : WithTop ℝ≥0) < θ → ‖x v‖ < r)
    (s t : ℝ≥0) (hst : s ≤ t) (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 < ε)
    (hgrid : ∀ k < N, ∀ v : ℝ≥0, gp s t N k ≤ v → v < gp s t N (k + 1) →
      (v : WithTop ℝ≥0) < θ → ‖x v - x (gp s t N k)‖ ≤ ε)
    (J : ℝ) (hJ0 : 0 ≤ J) (hJ : ∀ v : ℝ≥0, 0 < v → v ≤ t → (v : WithTop ℝ≥0) ≤ θ →
      ‖x v - Function.leftLim x v‖ ^ 2 ≤ J)
    (C1 C2 Cb Ca ω1 ω2 G ρ : ℝ) (hC1 : ∀ z, ‖fderiv ℝ f z‖ ≤ C1)
    (hC2 : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C2) (hCb : ∀ z, ‖z‖ ≤ r → ‖b z‖ ≤ Cb)
    (hCa : ∀ z, ‖z‖ ≤ r → ∀ i j, |a z i j| ≤ Ca)
    (hω1 : ∀ z z', dist z z' ≤ ε → ‖fderiv ℝ f z - fderiv ℝ f z'‖ ≤ ω1)
    (hω2 : ∀ z z', dist z z' ≤ 2 * ε →
      ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) z'‖ ≤ ω2)
    (hCbp : 0 ≤ Cb) (hCap : 0 ≤ Ca) (hω1p : 0 ≤ ω1)
    (hG : ∀ z, |diffusionMatrixOperator a b f z| ≤ G)
    (hvan : ∀ z, ρ < ‖z‖ → diffusionMatrixOperator a b f z = 0) :
    |(f (stp x θ t) - f (stp x θ s) -
        ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (stp x θ u.toNNReal)) -
      ∑ k ∈ Finset.range N, martK f x y α θ s t N k| ≤
      (((t : ℝ) - s) * (d * ω1 * Cb + (d : ℝ) ^ 2 * Ca * ω2) +
        ((t : ℝ) - s) * G * (if θ < (t : WithTop ℝ≥0) ∧ ‖x θ.untopA‖ ≤ ρ then 1 else 0)) +
      ∑ k ∈ Finset.range N, (ω2 * ‖dZ x θ s t N k‖ ^ 2 +
        C1 * ∑ i, |dB y θ s t N k i - dIB b x θ s t N k i| +
        (1 / 2) * C2 * ∑ i, ∑ j, |dA α θ s t N k i j - dIA a x θ s t N k i j| +
        (1 / 2) * C2 * (2 * d * ε * betaK y θ s t N k + (d + 1) * betaK y θ s t N k ^ 2)) +
      N * (8 * C2 + (1 / 2) * C2 * d) * J := by sorry
