-- Prove2me | Theorems.hex_3b.hex_4d.Thm_SampQueryLB_LSISampling_lemma_8_17
-- name    : SampQueryLB.LSISampling.lemma_8_17
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:42:10.301307+00:00
-- url     : https://prove2.me/theorems/3b4d3943-6fcc-54a1-a7f2-733b55c088f7
-- title:
--   Lemma 8.17 — Gaussian estimates: $\int_0^Me^{y^2/2}dy\le\frac{2e^{M^2/2}}M$ and $\bar\Phi(y_+)\big(1+\delta+\log\frac1{\bar\Phi(y_+)}\big)\int_{y_-}^{y_+}e^{y^2/2}dy\le C\frac{e^{t^2/2}}t$
-- statement:
--   Write $\varphi(s)=(2\pi)^{-1/2}e^{-s^2/2}$ for the standard Gaussian density and $\bar\Phi(y):=\int_y^\infty\varphi(s)\,ds$ for the standard Gaussian tail.
--
--   **Lemma 8.17 (Gaussian estimates).**
--
--   1. For $M\ge1$,
--   $$\int_0^Me^{y^2/2}\,dy\ \le\ \frac{2e^{M^2/2}}M.$$
--   2. Let $t\ge4$, $y_-\in[-t,t]$, $y_+\ge y_-$, and $\delta:=\dfrac{t^2-y_-^2}2$. Then
--   $$\bar\Phi(y_+)\Big(1+\delta+\log\frac1{\bar\Phi(y_+)}\Big)\int_{y_-}^{y_+}e^{y^2/2}\,dy\ \le\ C\,\frac{e^{t^2/2}}t$$
--   for a universal constant $C$.
--
--   These bound the Hardy quantities of the latitude law tilted by the hinge, which involve tails of shifted Gaussians and integrals of $e^{y^2/2}$ over shifted intervals, in the proof of the angular log-Sobolev inequality (Lemma 8.14).
--
--   **Formalization Note.** $C>0$ is chosen before $t,y_-,y_+$. The integrals over $[0,M]$ and $[y_-,y_+]$ are interval integrals, and $\bar\Phi(y)$ is the integral of $\varphi$ over $(y,\infty)$.
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 77, Lemma 8.17 (PDF p. 80); proof in Appendix C.2

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap

open MeasureTheory
open scoped ContDiff

namespace SampQueryLB.LSISampling

theorem lemma_8_17 :
    (∀ M : ℝ, 1 ≤ M →
      ∫ y in (0 : ℝ)..M, Real.exp (y ^ 2 / 2) ≤ 2 * Real.exp (M ^ 2 / 2) / M) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 4 ≤ t → ∀ ym : ℝ, -t ≤ ym → ym ≤ t → ∀ yp : ℝ, ym ≤ yp →
      (∫ s in Set.Ioi yp, phi s) *
          (1 + (t ^ 2 - ym ^ 2) / 2 + Real.log (1 / ∫ s in Set.Ioi yp, phi s)) *
          (∫ y in ym..yp, Real.exp (y ^ 2 / 2)) ≤
        C * (Real.exp (t ^ 2 / 2) / t) := by sorry

end SampQueryLB.LSISampling
