-- Prove2me | Theorems.hex_48.hex_7f.Thm_UniformKIV_quantile_comparison_inference
-- name    : UniformKIV.quantile_comparison_inference
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:35:48.135484+00:00
-- url     : https://prove2.me/theorems/487fba48-0528-5f31-84bb-954d4d84f6a2
-- title:
--   Confidence-ball validity and sharpness from two quantile comparisons
-- statement:
--   Let $e=s\|h_0-\hat h\|$ with $s>0$ and let $t$ be a random radius. On an event with exceptional probability at most $\eta$, suppose $q_- - R\le t\le q_+ + R$. Assume $P(e\le q_-+A)\ge1-\chi-2\eta$ and $P(e\le q_+-A)\le1-\chi+2\eta$. If $L\le q_-$, $L>R$, and $0\le\delta\le1/2$ satisfies $A+R\le\delta(L-R)$, the ball with center $\hat h$ and scale $t/s$ applied to the ball of radius $1+\delta$ satisfies
--   $$P(h_0\in C)\ge1-\chi-3\eta,\qquad P(h_0\in(1-2\delta)C+2\delta\hat h)\le1-\chi+3\eta.$$
--
--   This is the probability and norm comparison in the incremental-factor argument.
-- source:
--   Singh and Vijaykumar, https://arxiv.org/pdf/2302.06578, proof of Proposition 1(a), pp. 65–66, steps 1–4 of validity and sharpness. Invoked by Lob, Singh and Vijaykumar, Appendix I.3, pp. 103–104.

import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Mathlib.Tactic

open MeasureTheory UniformKIV

theorem UniformKIV.quantile_comparison_inference {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → H) (target : H) (t : Ω → ℝ) (s δ χ η A R L qlo qhi : ℝ)
    (hs : 0 < s) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (hL : L ≤ qlo) (hpos : 0 < L-R) (hm : A+R ≤ δ*(L-R))
    (E : Set Ω) (hbad : P.real Eᶜ ≤ η)
    (ht : ∀ x ∈ E, qlo - R ≤ t x ∧ t x ≤ qhi + R)
    (hlow : 1-χ-2*η ≤ P.real {x | s*‖target-f x‖ ≤ qlo+A})
    (hupp : P.real {x | s*‖target-f x‖ ≤ qhi-A} ≤ 1-χ+2*η) :
    let C := fun x => {g | ∃ h : H, ‖h‖ ≤ 1+δ ∧ g = f x + (t x / s) • h}
    IsValidSet P C target χ (3*η) ∧ IsSharpSet P C f target χ (2*δ) (3*η) := by sorry
