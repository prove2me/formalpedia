-- Prove2me | Theorems.hex_10.hex_27.Thm_CCProphetSec_lemma_5_2
-- name    : CCProphetSec.lemma_5_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:27:33.570617+00:00
-- url     : https://prove2.me/theorems/10278b97-3409-58cb-9dc3-15efba8273c5
-- title:
--   Lemma 5.2 — general algorithms need Ω(√ln(1/ε)) copies
-- statement:
--   There are $c,\varepsilon_0>0$ such that for every $\varepsilon\in(0,\varepsilon_0]$ and every $k\ge1$ with $k<c\sqrt{\ln(1/\varepsilon)}$, there is an instance on which no general algorithm on $k$ copies achieves $\mathbb E[\mathrm{ALG}]\ge(1-\varepsilon)\mathbb E[\mathrm{OPT}]$.
--
--   Differences from the source:
--   - encoding: Ω(·) of the competition complexity as ε → 0 → explicit c, ε₀ > 0 such that for every ε ∈ (0, ε₀] every k ≥ 1 below c·√ln(1/ε) fails (¬ Achieves); reason: the smallest working k is then ≥ c·√ln(1/ε); if no k works the bound holds as for an infinite complexity
--   - encoding: general algorithms: decisions on 'all available information' with possibly random output → IsGeneral: measurable non-anticipating rules seeing identity, time, value and mark of every arrived reward; private randomness from the marks; reason: a uniform seed (the first arrival's mark) generates any private randomness; non-anticipation is the online constraint
--   - encoding: instances F ∈ Δ* = ⋃_n Δ^n, rewards V_{i,j}, i ∈ [n], j ∈ [k] → every n : ℕ and F : Fin n → Measure ℝ≥0 with each F i a probability measure; rewards indexed by Fin n × Fin k (0-based); reason: same instances; n = 0 has E[OPT] = 0 and holds for every nonempty class
--   - encoding: E[ALG], E[OPT] → lower Lebesgue integrals in [0, ∞] (ℝ≥0∞), factor ENNReal.ofReal (1 − ε); reason: values are non-negative; Δ has no finite-mean condition, so infinite expectations are allowed
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Lemma 5.2, p. 17

import Mathlib
import Definitions.hex_63.hex_08.Def_CCProphetSec_Achieves
import Definitions.hex_f6.hex_c2.Def_CCProphetSec_IsGeneral

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **Lemma 5.2** (Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Lemma 5.2, p. 17, PDF 17).

"The `(1 − ε)`-competition complexity of the class of general algorithms is `Ω(√ln(1/ε))`."

**Formalization Note.** `Ω` is as `ε → 0⁺` and about the smallest `k` that works: there are
`c > 0` and `ε₀ > 0` such that for every `ε ∈ (0, ε₀]`, no `k ≥ 1` with `k < c·√ln(1/ε)` lets a
general algorithm reach `(1 − ε)·E[OPT]` on every instance. General algorithms are the measurable
non-anticipating rules of `IsGeneral`. -/
theorem lemma_5_2 :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∀ k : ℕ, 0 < k →
      (k : ℝ) < c * Real.sqrt (Real.log (1 / ε)) → ¬ Achieves IsGeneral ε k := by sorry

end CCProphetSec
