-- Prove2me | Theorems.hex_1b.hex_ce.Thm_OAI_NumberTheory_ABC_Effective_log_radical_bound
-- name    : OAI.NumberTheory.ABC.Effective.log_radical_bound
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T15:01:08.072128+00:00
-- url     : https://prove2.me/theorems/1bcec441-51dc-529e-ad9a-642659290d2b
-- title:
--   §1.3 — beyond the height threshold, log rad(abc) > (1 − η) log c
-- statement:
--   OpenAI, p. 3: “Write $\mathcal{I}_j = [2^{2^j}, 2^{2^{j+1}})$ for $j = 0, 1, \dots$. For $0 < \eta < 1$ call $j$ exceptional if a triple as in Theorem A has $c \in \mathcal{I}_j$ and $\log \mathrm{rad}(abc) \le (1-\eta)\log c$.” And: “Take $\eta = \varepsilon/(1+\varepsilon)$. The exceptional intervals are exactly those containing a triple with $c \ge \mathrm{rad}(abc)^{1+\varepsilon}$.” On p. 1 the paper announces “an explicit threshold for $c$ beyond which $c \le \mathrm{rad}(abc)^{1+\varepsilon}$”.
--
--   The statement: for every real $\eta$ with $0 < \eta < 1/2$ and all natural numbers $a, b, c$ with $a > 0$, $b > 0$, $a + b = c$ and $a$, $b$ coprime, if `heightThreshold η` (a natural number of the bundle [`Def_ABCEffective`](https://prove2.me/theorems/3d0e4b22-25ed-53aa-8bcf-0809d03e97fd)) is at most $\log c$ then $(1-\eta)\log c < \log \mathrm{rad}(abc)$. It is OpenAI's comparator statement `log_radical_bound`, unchanged apart from its docstring.
--
--   *Formalization note.* The paper has no printed statement of this form; the closest is the announcement on p. 1 of a threshold beyond which $c \le \mathrm{rad}(abc)^{1+\varepsilon}$, which the paper then gives as Theorem A (1.1), with $\mathrm{tow}_6(10^{15}N)$. On p. 3 the paper calls a triple (via its height interval) exceptional when $\log \mathrm{rad}(abc) \le (1-\eta)\log c$. This statement is the negation of that condition, for triples whose logarithmic height $\log c$ is at least the Lean's threshold `heightThreshold η`, which the paper does not state. The Lean restricts $\eta$ to $0 < \eta < 1/2$, the paper's range being $0 < \eta < 1$; under the paper's $\eta = \varepsilon/(1+\varepsilon)$ the Lean's range is $0 < \varepsilon < 1$.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf, p. 3, §1.3 (exceptional ranges of height); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveABC.lean (result family 383), Apache License 2.0

import Definitions.hex_3d.hex_0e.Def_ABCEffective

namespace OAI.NumberTheory.ABC.Effective

theorem log_radical_bound :
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (heightThreshold η : ℝ) ≤ Real.log c →
    (1 - η) * Real.log c < Real.log (radical (a * b * c)) := by
  sorry

end OAI.NumberTheory.ABC.Effective
