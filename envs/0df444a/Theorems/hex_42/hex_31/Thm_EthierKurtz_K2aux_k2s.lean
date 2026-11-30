-- Prove2me | Theorems.hex_42.hex_31.Thm_EthierKurtz_K2aux_k2s
-- name    : EthierKurtz.K2aux.k2s
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:31:18.591104+00:00
-- url     : https://prove2.me/theorems/4231fb01-2463-44c6-a9db-c8823d00570d
-- title:
--   Quantitative single-space localized generator identity
-- statement:
--   This is the single-space quantitative form of the localized generator identity.
--
--   Let $X,B,A$ be adapted càdlàg processes such that each $X^i-B^i$ and $(X^i-B^i)(X^j-B^j)-A^{ij}$ is a local martingale (`IsSourceLocalMartingale`). Let $\tau$ be the exit time of $X$ from the ball of radius $r$. Let $f\in C^2$ with the constants and moduli of `key_bound`, with $Gf=0$ outside $B(0,\rho)$, $\rho<r$. Let $s\le t$, $N\ge1$, $\varepsilon>0$, $0<\iota\le\tfrac12$, and let $H$ be $\mathcal F_s$-measurable with $|H|\le C_H$. Assume the expected maximal jumps $J_X,J_B,J_{A^{ij}}$ up to $t\wedge\tau$ are finite. Then
--
--   $$
--   \Big|\mathbb E\Big[\Big(f(X^\tau_t)-f(X^\tau_s)-\int_s^tGf(X^\tau_u)\,du\Big)H\Big]\Big|\le C_H\,\mathrm{k2err}\big(\varepsilon,N,\iota;J_X,J_B,J_A,p_{\rm disc},p_{\rm osc}\big),
--   $$
--
--   where
--
--   $$
--   p_{\rm disc}=\sum_iP\big(\sup_{u\le t\wedge\tau}|B^i_u-\textstyle\int_0^ub_i(X)|\ge\iota\big)+\sum_{i,j}P\big(\sup_{u\le t\wedge\tau}|A^{ij}_u-\textstyle\int_0^ua_{ij}(X)|\ge\iota\big)
--   $$
--
--   and $p_{\rm osc}=P\big(\exists\,u,v\le t,\ |u-v|\le\frac{t-s}{N},\ |X^\tau_u-X^\tau_v|\ge\varepsilon/2\big)$.
--
--   Together with the localized modulus of continuity (K1), this yields the generator limit by letting $\varepsilon\to0$, $N\to\infty$, $\iota\to0$, and then $n\to\infty$.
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

theorem k2s {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ha : Continuous a)
    (hb : Continuous b) (P : Measure Ω) [IsProbabilityMeasure P]
    (X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (A : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ℱ : Filtration ℝ≥0 mΩ)
    (hXad : ∀ t, Measurable[ℱ t] (X t)) (hBad : ∀ t, Measurable[ℱ t] (B t))
    (hAad : ∀ t i j, Measurable[ℱ t] (fun w => A t w i j))
    (hXpath : HasCadlagPaths X) (hBpath : HasCadlagPaths B)
    (hApath : ∀ i j, HasCadlagPaths (fun t w => A t w i j))
    (hM : ∀ i, IsSourceLocalMartingale P ℱ (fun t w => X t w i - B t w i))
    (hMM : ∀ i j, IsSourceLocalMartingale P ℱ
      (fun t w => (X t w i - B t w i) * (X t w j - B t w j) - A t w i j))
    (r : ℝ) (hr : 0 < r) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f)
    (ρ : ℝ) (hρr : ρ < r) (hvan : ∀ z, ρ < ‖z‖ → diffusionMatrixOperator a b f z = 0)
    (C0 C1 C2 Cb Ca G : ℝ) (hC0 : ∀ z, |f z| ≤ C0) (hC1 : ∀ z, ‖fderiv ℝ f z‖ ≤ C1)
    (hC2 : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C2)
    (hCb : ∀ z, ‖z‖ ≤ r → ‖b z‖ ≤ Cb) (hCa : ∀ z, ‖z‖ ≤ r → ∀ i j, |a z i j| ≤ Ca)
    (hG : ∀ z, |diffusionMatrixOperator a b f z| ≤ G)
    (ε ω1 ω2 : ℝ) (hε : 0 < ε)
    (hω1 : ∀ z z', dist z z' ≤ ε → ‖fderiv ℝ f z - fderiv ℝ f z'‖ ≤ ω1)
    (hω2 : ∀ z z', dist z z' ≤ 2 * ε →
      ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) z'‖ ≤ ω2)
    (hCbp : 0 ≤ Cb) (hCap : 0 ≤ Ca) (hω1p : 0 ≤ ω1)
    (s t : ℝ≥0) (hst : s ≤ t) (N : ℕ) (hN : 0 < N) (ι : ℝ) (hι : 0 < ι) (hι2 : ι ≤ 1 / 2)
    (H : Ω → ℝ) (hH : StronglyMeasurable[ℱ s] H) (CH : ℝ) (hCH : ∀ w, |H w| ≤ CH)
    (hJX : expectedStoppedMaxJump P X 2 t (diffusionExit X r) ≠ ∞)
    (hJB : expectedStoppedMaxJump P B 2 t (diffusionExit X r) ≠ ∞)
    (hJA : ∀ i j, expectedStoppedMaxJump P (fun t w => A t w i j) 1 t (diffusionExit X r) ≠ ∞) :
    |∫ w, (f (stoppedProcess X (diffusionExit X r) t w) -
        f (stoppedProcess X (diffusionExit X r) s w) -
        ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
          (stoppedProcess X (diffusionExit X r) u.toNNReal w)) * H w ∂P| ≤
      CH * k2err d C0 C1 C2 Cb Ca G ω1 ω2 ε r ρ ((t : ℝ) - s) N ι
        (expectedStoppedMaxJump P X 2 t (diffusionExit X r)).toReal
        (expectedStoppedMaxJump P B 2 t (diffusionExit X r)).toReal
        (∑ i, ∑ j, (expectedStoppedMaxJump P (fun t w => A t w i j) 1 t
          (diffusionExit X r)).toReal)
        (∑ i, (P {w | ENNReal.ofReal ι ≤ diffusionDiscrepancy X (fun t w => B t w i)
            (fun x => b x i) t (diffusionExit X r) w}).toReal +
          ∑ i, ∑ j, (P {w | ENNReal.ofReal ι ≤ diffusionDiscrepancy X (fun t w => A t w i j)
            (fun x => a x i j) t (diffusionExit X r) w}).toReal)
        (P {w | ∃ u v : ℝ≥0, u ≤ t ∧ v ≤ t ∧ dist u v ≤ ((t : ℝ) - s) / N ∧
          ε / 2 ≤ ‖stoppedProcess X (diffusionExit X r) u w -
            stoppedProcess X (diffusionExit X r) v w‖}).toReal := by sorry
