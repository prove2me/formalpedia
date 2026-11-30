-- Prove2me | Theorems.hex_03.hex_cd.Thm_AMPLowDeg_RankOne_bayes_chan
-- name    : AMPLowDeg.RankOne.bayes_chan
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:27:38.277792+00:00
-- url     : https://prove2.me/theorems/03cd6ee8-6608-48a4-8665-cf6bb70d6225
-- title:
--   Bayes formula for the auxiliary Gaussian channel
-- statement:
--   Let $\theta\in\mathbb R^n$ have i.i.d. coordinates with law $\pi$ (all moments finite), $Z\sim\mathcal N(0,I_n)$ independent, $s>0$, and $H=s\theta+\sqrt sZ$. For measurable $g,\Phi:\mathbb R^n\to\mathbb R$ of polynomial growth,
--
--   $$\mathbb E\big[g(\theta)\Phi(H)\big]=\mathbb E\Big[\Big(\int g\,d\textstyle\bigotimes_{i}\pi_{s,H_i}\Big)\Phi(H)\Big].$$
--
--   Equivalently, the conditional law of $\theta$ given $R=\sqrt s\theta+Z$ is the product of scalar posteriors (4.2).
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, eq. (4.2), p. 11

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem bayes_chan (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (n : ℕ) (s : ℝ) (hs : 0 < s) (g Φ : (Fin n → ℝ) → ℝ) (hg : Measurable g) (hΦ : Measurable Φ)
    (hgb : ∃ C : ℝ, ∃ L : ℕ, ∀ θ, |g θ| ≤ C * (1 + ‖θ‖) ^ L)
    (hΦb : ∃ C : ℝ, ∃ L : ℕ, ∀ h, |Φ h| ≤ C * (1 + ‖h‖) ^ L) :
    ∫ w, g w.1 * Φ (Hfield s w) ∂(chanLaw π n) =
      ∫ w, (∫ θ, g θ ∂(Measure.pi fun i => post π s (Hfield s w i))) * Φ (Hfield s w)
        ∂(chanLaw π n) := by sorry

end AMPLowDeg.RankOne
