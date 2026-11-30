-- Prove2me | Theorems.hex_16.hex_2a.Thm_FoundationsML_ModelSelection_holdout_selection_factor_three_oracle_inequality
-- name    : FoundationsML.ModelSelection.holdout_selection_factor_three_oracle_inequality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:18:55.377778+00:00
-- url     : https://prove2.me/theorems/162a593f-bb85-5be2-9207-e08c78a17cc3
-- title:
--   Factor-three oracle inequality for validation selection: $R(g_{\hat\jmath})\le3R(g_j)+\frac6m\log\frac{2K}\delta$
-- statement:
--   An oracle inequality for validation-based selection with a fast $\log(K/\delta)/m$ deviation term and no square root, at the price of a multiplicative constant $3$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$, $c$ a target labeling, and $g_0,\dots,g_{K-1}$ hypotheses with measurable disagreement sets, fixed independently of the validation sample $S\sim D^m$, $m\ge1$. Let $\hat\jmath(S)$ be any index minimizing the validation error, as in the cross-validation rule (4.7):
--   $$\widehat R_S(g_{\hat\jmath(S)})\le\widehat R_S(g_j)\quad\text{for all }j .$$
--   Write $R(g)=\mathbb P_{x\sim D}[g(x)\ne c(x)]$. Then for every $\delta>0$, with probability at least $1-\delta$, simultaneously for all $j$,
--   $$R(g_{\hat\jmath})\le3\,R(g_j)+\frac{6}{m}\log\frac{2K}{\delta}.$$
--
--   Taking $j$ to be the best candidate, the selected hypothesis is within a factor $3$ of the best one plus $O(\log(K/\delta)/m)$. When the best candidate has small error, this is much faster than the $O(\sqrt{\log(K/\delta)/m})$ rate of the Hoeffding-based analysis of Section 4.4.
--
--   **Formalization Note.** For $K=0$ the event is the whole sample space. The selection rule $\hat\jmath$ need not be measurable; the probability is Lean's outer measure.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation, selection rule eq. (4.7)), pp. 68-71; exponential-moment (Chernoff) argument of Appendix D with a union bound over 2K one-sided events

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Square-root-free ("factor-three") oracle inequality for selecting among `K` fixed candidates
by minimal validation error (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*,
2nd ed., 2018, Section 4.4, eq. (4.7); exponential-moment argument of Appendix D): with probability at
least `1 − δ`, `R(g_sel) ≤ 3 R(g_j) + 6 log(2K/δ)/m` for every `j`. -/
theorem holdout_selection_factor_three_oracle_inequality {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → Fin K)
    (hsel : ∀ S j, EmpiricalError S c (g (sel S)) ≤ EmpiricalError S c (g j))
    (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S | ∀ j : Fin K, GeneralizationError D c (g (sel S)) ≤
          3 * GeneralizationError D c (g j) + 6 * Real.log (2 * K / δ) / m}).toReal := by sorry

end FoundationsML.ModelSelection
