-- Prove2me | Theorems.hex_02.hex_77.Thm_CCProphetSec_theorem_3_1
-- name    : CCProphetSec.theorem_3_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:32:54.395943+00:00
-- url     : https://prove2.me/theorems/0277407b-2187-51b0-8293-07d2a04d0cc5
-- title:
--   Theorem 3.1 — single-threshold algorithms: competition complexity Θ(ln(1/ε)), achieved by a blind single threshold
-- statement:
--   There are absolute constants $c,C,\varepsilon_0>0$ such that for every $\varepsilon\in(0,\varepsilon_0]$: the $(1-\varepsilon)$-competition complexity $k$ of single-threshold algorithms exists and
--   $$c\ln(1/\varepsilon)\ \le\ k\ \le\ C\ln(1/\varepsilon);$$
--   moreover some $k'\ge1$ with $k'\le C\ln(1/\varepsilon)$ and some constant quantile $a\in[0,1)$ are such that the blind single-threshold algorithm with $\alpha\equiv a$, fixed before the instance, achieves $\mathbb E[\mathrm{ALG}]\ge(1-\varepsilon)\mathbb E[\mathrm{OPT}]$ on $k'$ copies of every instance.
--
--   Differences from the source:
--   - encoding: Θ/O/Ω of the competition complexity as ε → 0 → explicit absolute constants c, C > 0 and ε₀ > 0 with the bound for every ε ∈ (0, ε₀]; the competition complexity as the predicate IsCompetitionComplexity (smallest positive k that works, existence included); reason: Θ as ε → 0⁺ means exactly such constants; the predicate avoids sInf ∅ = 0
--   - reading: single-threshold and blind single-threshold algorithms: 'returns the first value exceeding τ' with all distributions assumed continuous 'without loss by allowing the algorithms to use randomization to break ties' (p. 8) → ties V = τ(t) are broken by the reward's independent uniform mark: accept iff (V, U) > (τ(t), u(t)) lexicographically; u ≡ 1 is the deterministic rule; reason: the paper's positive results are proved for continuous distributions and extended to all of Δ by this device; instances keep atoms (the hardness instances are point masses)
--   - encoding: instances F ∈ Δ* = ⋃_n Δ^n, rewards V_{i,j}, i ∈ [n], j ∈ [k] → every n : ℕ and F : Fin n → Measure ℝ≥0 with each F i a probability measure; rewards indexed by Fin n × Fin k (0-based); reason: same instances; n = 0 has E[OPT] = 0 and holds for every nonempty class
--   - encoding: E[ALG], E[OPT] → lower Lebesgue integrals in [0, ∞] (ℝ≥0∞), factor ENNReal.ofReal (1 − ε); reason: values are non-negative; Δ has no finite-mean condition, so infinite expectations are allowed
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Theorem 3.1, p. 9

import Mathlib
import Definitions.hex_21.hex_a2.Def_CCProphetSec_IsCompetitionComplexity
import Definitions.hex_1d.hex_77.Def_CCProphetSec_IsSingleThreshold
import Definitions.hex_b7.hex_91.Def_CCProphetSec_IsBlind

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **Theorem 3.1** (Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Theorem 3.1, p. 9, PDF 9).

"The `(1 − ε)`-competition complexity of the class of single-threshold algorithms is
`Θ(ln(1/ε))`. Moreover, this can be achieved using a blind single-threshold algorithm."

**Formalization Note.**
* `Θ` is as `ε → 0⁺`: there are absolute constants `0 < c`, `0 < C` and `ε₀ > 0` such that for
  every `ε ∈ (0, ε₀]` the competition complexity exists (`IsCompetitionComplexity`, Definition 2.1)
  and lies in `[c·ln(1/ε), C·ln(1/ε)]`.
* "Moreover": for every such `ε` there are `k ≥ 1` with `k ≤ C·ln(1/ε)` and a constant quantile
  `a ∈ [0, 1)` such that the blind single-threshold algorithm with `α ≡ a` (chosen before the
  instance) reaches `(1 − ε)·E[OPT]` on `k` copies of every instance.
* Single-threshold algorithms break ties with the reward's mark (`IsSingleThreshold`), as p. 8
  prescribes for the positive results; instances are arbitrary laws on `[0, ∞)`, atoms allowed. -/
theorem theorem_3_1 :
    ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
      (∃ k : ℕ, IsCompetitionComplexity IsSingleThreshold ε k ∧
        c * Real.log (1 / ε) ≤ k ∧ (k : ℝ) ≤ C * Real.log (1 / ε)) ∧
      (∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ C * Real.log (1 / ε) ∧
        ∃ a : ℝ, a ∈ Set.Ico (0 : ℝ) 1 ∧ Achieves (IsBlind fun _ => a) ε k) := by sorry

end CCProphetSec
