-- Prove2me | Theorems.hex_2b.hex_40.Thm_CCProphetSec_theorem_5_1
-- name    : CCProphetSec.theorem_5_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:31:41.962484+00:00
-- url     : https://prove2.me/theorems/2b40a3a7-8153-55b7-972f-f5bf3c821160
-- title:
--   Theorem 5.1 — general algorithms: competition complexity Θ(√ln(1/ε))
-- statement:
--   There are absolute constants $c,C,\varepsilon_0>0$ such that for every $\varepsilon\in(0,\varepsilon_0]$ the $(1-\varepsilon)$-competition complexity $k$ of general online algorithms in the continuous-time prophet secretary model with $k$ i.i.d. copies of every reward exists and
--   $$c\sqrt{\ln(1/\varepsilon)}\ \le\ k\ \le\ C\sqrt{\ln(1/\varepsilon)}.$$
--   Here $k$ is the smallest positive integer such that for every instance (any $n$, any distributions $F_1,\dots,F_n$ on $[0,\infty)$) some general (adaptive, randomized, non-anticipating) algorithm facing $k$ copies of each reward with independent uniform arrival times has $\mathbb E[\mathrm{ALG}]\ge(1-\varepsilon)\,\mathbb E[\max_i V_i]$, the benchmark being the maximum of the original $n$ rewards.
--
--   Differences from the source:
--   - encoding: Θ/O/Ω of the competition complexity as ε → 0 → explicit absolute constants c, C > 0 and ε₀ > 0 with the bound for every ε ∈ (0, ε₀]; the competition complexity as the predicate IsCompetitionComplexity (smallest positive k that works, existence included); reason: Θ as ε → 0⁺ means exactly such constants; the predicate avoids sInf ∅ = 0
--   - encoding: general algorithms: decisions on 'all available information' with possibly random output → IsGeneral: measurable non-anticipating rules seeing identity, time, value and mark of every arrived reward; private randomness from the marks; reason: a uniform seed (the first arrival's mark) generates any private randomness; non-anticipation is the online constraint
--   - encoding: instances F ∈ Δ* = ⋃_n Δ^n, rewards V_{i,j}, i ∈ [n], j ∈ [k] → every n : ℕ and F : Fin n → Measure ℝ≥0 with each F i a probability measure; rewards indexed by Fin n × Fin k (0-based); reason: same instances; n = 0 has E[OPT] = 0 and holds for every nonempty class
--   - encoding: E[ALG], E[OPT] → lower Lebesgue integrals in [0, ∞] (ℝ≥0∞), factor ENNReal.ofReal (1 − ε); reason: values are non-negative; Δ has no finite-mean condition, so infinite expectations are allowed
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Theorem 5.1, p. 13

import Mathlib
import Definitions.hex_21.hex_a2.Def_CCProphetSec_IsCompetitionComplexity
import Definitions.hex_f6.hex_c2.Def_CCProphetSec_IsGeneral

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **Theorem 5.1** (Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Theorem 5.1, p. 13, PDF 13). The paper's main result.

"The `(1 − ε)`-competition complexity of the class of general algorithms is `Θ(√ln(1/ε))`."

**Formalization Note.**
* `Θ` is as `ε → 0⁺`: there are absolute constants `0 < c`, `0 < C` and `ε₀ > 0` such that for
  every `ε ∈ (0, ε₀]` the `(1 − ε)`-competition complexity of general algorithms exists
  (`IsCompetitionComplexity`: the smallest positive `k` such that for every instance some general
  algorithm on `k` copies has `E[ALG] ≥ (1 − ε)·E[OPT]`, Definition 2.1) and lies in
  `[c·√ln(1/ε), C·√ln(1/ε)]`.
* General algorithms (`IsGeneral`): measurable, non-anticipating decision rules that see the
  identity, arrival time and value of every reward that has arrived (current one included) and
  private uniform randomness; they may depend on the instance, `k` and `ε`.
* Instances: every `n` and every family of probability laws on `[0, ∞)` (atoms and infinite means
  allowed); `OPT` is the maximum of the original `n` rewards (no copies); expectations in
  `[0, ∞]`. -/
theorem theorem_5_1 :
    ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
      ∃ k : ℕ, IsCompetitionComplexity IsGeneral ε k ∧
        c * Real.sqrt (Real.log (1 / ε)) ≤ k ∧ (k : ℝ) ≤ C * Real.sqrt (Real.log (1 / ε)) := by sorry

end CCProphetSec
