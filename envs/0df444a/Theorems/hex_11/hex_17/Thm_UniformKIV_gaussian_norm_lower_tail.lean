-- Prove2me | Theorems.hex_11.hex_17.Thm_UniformKIV_gaussian_norm_lower_tail
-- name    : UniformKIV.gaussian_norm_lower_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:13:32.231263+00:00
-- url     : https://prove2.me/theorems/1117393f-e40f-5adc-8109-e93b5e4612f6
-- title:
--   Lower tail of the norm of a Hilbert-space Gaussian (Lemma D.3, probabilistic part)
-- statement:
--   Let $Z$ be a centred Gaussian random element of a separable real Hilbert space $H$ with covariance operator $\Sigma$. Suppose that $\langle h,\Sigma h\rangle\le s^2\|h\|^2$ for all $h\in H$, i.e. $\|\Sigma\|_{op}\le s^2$ with $s\ge0$, and that $\tau\le E\|Z\|^2$. Then for every $\eta\in(0,1)$, with probability at least $1-\eta$,
--
--   $$\|Z\|_H\ \ge\ \sqrt{\tau}-\Big\{2+\sqrt{2\log(1/\eta)}\Big\}\,s .$$
--
--   This is the probabilistic content of Lemma D.3. Borell's inequality for the Gaussian process $t\mapsto\langle Z,t\rangle$ on the unit ball (whose variance is at most $\|\Sigma\|_{op}$) bounds the variance of $\|Z\|$ by $4s^2$, so $E\|Z\|\ge\sqrt{E\|Z\|^2}-2s$; the lower deviation bound of Borell's inequality then gives $\|Z\|\ge E\|Z\|-s\sqrt{2\log(1/\eta)}$ with probability $1-\eta$. Combined with the trace and operator-norm bounds of Lemmas D.1 and D.2 it yields Proposition 2.
--
--   **Formalization Note.** $\tau$ is any lower bound of the second moment (Bochner integral of $\|z\|^2$); when that integral is not finite the statement is trivial.
-- source:
--   Lob, Singh and Vijaykumar, arXiv:2511.21603v3, https://arxiv.org/abs/2511.21603, Lemma D.3 and its proof, steps 1 and 3 (pp. 47-48), using Borell's inequality.

import Mathlib
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

theorem UniformKIV.gaussian_norm_lower_tail {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) (C : E →L[ℝ] E) (hν : IsGaussianWithCov ν C)
    (s τ : ℝ) (hs : 0 ≤ s) (hC : ∀ h : E, ⟪h, C h⟫_ℝ ≤ s ^ 2 * ‖h‖ ^ 2)
    (hτ : τ ≤ ∫ z, ‖z‖ ^ 2 ∂ν) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    1 - η ≤ (ν {z : E | Real.sqrt τ - (2 + Real.sqrt (2 * Real.log (1 / η))) * s ≤ ‖z‖}).toReal := by sorry
