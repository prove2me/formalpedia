-- Prove2me | Theorems.hex_48.hex_3f.Thm_QuerySampleRev_Supplement_theorem_37
-- name    : QuerySampleRev.Supplement.theorem_37
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-11-16T07:21:25.632503+00:00
-- url     : https://prove2.me/theorems/483ff644-cbeb-4ce6-acb1-744f04f59102
-- title:
--   Theorem 37 — regular: $O\big(\varepsilon^{-3}\log\frac1\delta\big)$ samples and no pricing queries suffice
-- statement:
--   **Theorem 37.** There is an absolute constant $C>0$ such that for every $0<\varepsilon\le1/4$ and $0<\delta\le1/4$ there is a learning algorithm that is $(\varepsilon,\delta)$-PAC for the family of regular distributions and draws at most
--   $$ \frac{C}{\varepsilon^{3}}\log\frac1\delta $$
--   value samples and makes no pricing query, on every execution.
--
--   This is the sample complexity upper bound (sample access only) for regular distributions; together with the paper's lower bounds it locates the query-sample tradeoff for this family.
--
--   **Formalization Note** $C$ is chosen before $\varepsilon$ and $\delta$. Counts are the numbers of sample and query rounds before the stopping round; bounded counts force every run to stop.
--
--   Differences from the source:
--   - reading: $O(\cdot)$ → one absolute constant $C>0$ chosen before $\varepsilon,\delta$; reason: the standard reading of an asymptotic bound with explicit parameters; the stronger (uniform) reading
--   - encoding: draws at most $N$ samples and makes no pricing queries → on every execution: at most $N$ sample rounds and no query round before stopping; reason: §2.2: an upper bound on either count holds on every execution
--   - encoding: randomized adaptive learner of §2.2 → a measurable action rule of a uniform seed and the past observations, run on an i.i.d. value stream; reason: one uniform seed generates any internal randomization; same learners
--   - encoding: query and output prices $p\ge0$ → the learner may use any real price; reason: values are $\ge0$ almost surely, so a query at $p\le0$ is answered $1$ and an output $p\le0$ earns $0$; a learner using such prices is matched by one using $p=0$, so the existence claim is unchanged
--   - encoding: regular distributions (on $[0,\infty)$, with finite optimal revenue) → probability measures on $\mathbb R$ with no mass on $(-\infty,0)$, regular, $r^*<\infty$; reason: the standing assumptions of §2.1–2.2
-- source:
--   Jin, Tang, Wang, Zhang, Query-Sample Tradeoffs for Revenue Maximization (manuscript, sha256 c31ea3d3…), Theorem 37 (Restated), p.29 (PDF p.31); Theorem 37, Appendix B.2, p.48 (PDF p.50)

import Mathlib
import Definitions.hex_b3.hex_47.Def_QuerySampleRev_Supplement_IsPACFor
import Definitions.hex_b1.hex_51.Def_QuerySampleRev_Supplement_IsRegular

open MeasureTheory
open scoped ENNReal

namespace QuerySampleRev.Supplement

open QuerySampleRev

/-- **Theorem 37 (Restated; Upper Bound for Regular Distributions, sample access).** Jin, Tang, Wang, Zhang, *Query-Sample Tradeoffs for Revenue Maximization* (manuscript, sha256 c31ea3d3…), Theorem 37 (Restated), p.29 (PDF 31); Appendix B.2, p.48 (PDF 50): "Fix `0 < ε, δ ≤ 1/4`. For the family of regular distributions, there exists an `(ε, δ)`-PAC learning algorithm that draws at most `O((1/ε³) log(1/δ))` samples and makes no pricing queries."

The `O(·)` is one absolute constant `C > 0`, chosen before `ε` and `δ`. The access pattern holds on every
execution (every seed and value stream, §2.2: "Unless stated otherwise, an upper bound on either count holds
on every execution"). "Draws at most N samples and makes no pricing queries": the number of sample rounds before stopping is at
most the bound and there is no query round. Bounded counts force every run to stop.

**Formalization Note.** The range `0 < ε, δ ≤ 1/4` is the one printed in the restated theorem. -/
theorem theorem_37 :
    ∃ C : ℝ, 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
        ∃ L : Learner, IsPACFor IsRegular L ε δ ∧
          (∀ ω : Outcome,
            (sampleCount L ω : ℝ≥0∞) ≤ ENNReal.ofReal (C / ε ^ 3 * Real.log (1 / δ)) ∧ queryCount L ω = 0) := by sorry

end QuerySampleRev.Supplement
