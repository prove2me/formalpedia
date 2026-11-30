-- Prove2me | Theorems.hex_0d.hex_b5.Thm_FoundationsML_ModelSelection_excess_error_eq_bayes_score_indicator_diff
-- name    : FoundationsML.ModelSelection.excess_error_eq_bayes_score_indicator_diff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:03:12.542853+00:00
-- url     : https://prove2.me/theorems/0db52edb-3c4e-55f1-b44a-d6f7886d810e
-- title:
--   $R(h)-R(h^*)=\mathbb E[2h^*(x)(1_{h(x)<0}-1_{h^*(x)<0})]$ (proof of Lemma 4.5)
-- statement:
--   The excess error as an expectation of indicator differences (second step of the proof of Lemma 4.5).
--
--   Let $D_X$ be a probability distribution on a measurable space $X$, $\eta:X\to[0,1]$ measurable, $h^*(x)=\eta(x)-\frac12$ the Bayes scoring function, and $h:X\to\mathbb R$ measurable. With $R(h)=\mathbb E_{x\sim D_X}[\eta(x)1_{h(x)<0}+(1-\eta(x))1_{h(x)\ge0}]$,
--   $$R(h)-R(h^*)=\mathbb E_{x\sim D_X}\Big[2h^*(x)\big(1_{h(x)<0}-1_{h^*(x)<0}\big)\Big].$$
--
--   The book writes this step with the indicators $1_{h(x)\le0}-1_{h^*(x)\le0}$. With the sign convention $f_h(x)=+1$ iff $h(x)\ge0$ fixed at the start of Section 4.7, the strict indicators are the correct ones. The two versions differ exactly at points where $h(x)=0$ and $h^*(x)\ne0$, the source of the boundary-case issue in Lemma 4.5 (see `excess_error_identity` for the exact identity).
--
--   **Formalization Note.** The error $R$ is the platform definition `ScoringRisk`, and $h^*$ is `BayesScore`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, proof of Lemma 4.5, p. 75, first line of the display 'R(h) - R(h*) = E[2[h*(x)](1_{h(x)<=0} - 1_{h*(x)<=0})]' (with strict indicators matching the sign convention of p. 74)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The second step of the proof of Lemma 4.5 (Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, Section 4.7, p. 75), in the form matching the sign convention
`f_h(x) = +1` iff `h(x) ≥ 0`:
`R(h) − R(h*) = E_{x∼D_X}[2 h*(x) (1_{h(x)<0} − 1_{h*(x)<0})]`. -/
theorem excess_error_eq_bayes_score_indicator_diff {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) =
      ∫ x, 2 * BayesScore η x *
        ((if h x < 0 then (1 : ℝ) else 0) - (if BayesScore η x < 0 then (1 : ℝ) else 0)) ∂DX := by sorry

end FoundationsML.ModelSelection
