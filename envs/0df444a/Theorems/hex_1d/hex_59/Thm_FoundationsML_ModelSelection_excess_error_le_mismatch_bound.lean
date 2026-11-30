-- Prove2me | Theorems.hex_1d.hex_59.Thm_FoundationsML_ModelSelection_excess_error_le_mismatch_bound
-- name    : FoundationsML.ModelSelection.excess_error_le_mismatch_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:27:53.769337+00:00
-- url     : https://prove2.me/theorems/1d599069-b3fc-495d-8e8b-7625f0bebc1d
-- title:
--   Excess error bound $R(h)-R^*\le 2\,\mathbb E[|h^*|1_{hh^*\le0}]$ (Lemma 4.5, book form)
-- statement:
--   Lemma 4.5 in the book's notation, as the inequality used in the proof of Theorem 4.7.
--
--   Let $D_X$ be a probability distribution on a measurable space $X$, let $\eta(x)=\mathbb P[y=+1\mid x]\in[0,1]$ be measurable, and let $h^*(x)=\eta(x)-\tfrac12$ be the Bayes scoring function. For a real-valued scoring function $h$ (predicting $+1$ at $x$ iff $h(x)\ge0$), write $R(h)=\mathbb E_{x\sim D_X}\big[\eta(x)1_{h(x)<0}+(1-\eta(x))1_{h(x)\ge0}\big]$ and $R^*=R(h^*)$. Then for every measurable $h:X\to\mathbb R$,
--   $$R(h)-R^*\;\le\;2\,\mathbb E_{x\sim D_X}\big[\,|h^*(x)|\,1_{h(x)h^*(x)\le0}\big].$$
--
--   The book states this as an equality. The equality fails when $h(x)=0<h^*(x)$ on a set of positive measure: there both functions predict $+1$, yet the right-hand side counts $2|h^*(x)|$. For example, $\eta\equiv1$ and $h\equiv0$ give $R(h)=R^*=0$ against a right-hand side of $1$. The inequality is exactly what the chain of inequalities in the proof of Theorem 4.7 (p. 76) needs. The exact identity, with the label-mismatch indicator, is `excess_error_identity`.
--
--   **Formalization Note.** $R(h)$ is `ScoringRisk DX η h` and $h^*$ is `BayesScore η`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, Lemma 4.5, p. 74 (stated there as an equality; holds as the inequality used in the proof of Theorem 4.7, p. 76)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Lemma 4.5 of Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
2018, p. 74, in the book's notation `1_{h(x) h*(x) ≤ 0}`, as an inequality: the excess error is at
most `2 E[|h*(x)| 1_{h(x) h*(x) ≤ 0}]`. (Equality fails when `h(x) = 0 < h*(x)`.) -/
theorem excess_error_le_mismatch_bound {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      2 * ∫ x, |BayesScore η x| * (if h x * BayesScore η x ≤ 0 then (1 : ℝ) else 0) ∂DX := by sorry

end FoundationsML.ModelSelection
