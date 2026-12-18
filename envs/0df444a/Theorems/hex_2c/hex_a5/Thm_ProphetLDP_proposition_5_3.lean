-- Prove2me | Theorems.hex_2c.hex_a5.Thm_ProphetLDP_proposition_5_3
-- name    : ProphetLDP.proposition_5_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:19:42.058149+00:00
-- url     : https://prove2.me/theorems/2ca56f67-6e0d-51dc-b35d-701db4b0833d
-- title:
--   Proposition 5.3 — the instance X^q: lim_{q→0} W_ε(X^q)/V(X^q) = e^ε/(n−1+e^ε)
-- statement:
--   Let $n\ge1$ and $\varepsilon\ge0$. Let $X^q_n=1$ a.s. and, for $i\in[n-1]$, $X^q_i=1+e^{-\varepsilon}\frac{1-q}{q}$ with probability $q$ and $0$ with probability $1-q$, independent. Then
--   $$\lim_{q\to0^+}\frac{\mathcal W_\varepsilon(X^q)}{\mathcal V(X^q)}=\frac{e^\varepsilon}{n-1+e^\varepsilon}.$$
--
--   Differences from the source:
--   - reading: n and ε unquantified in Proposition 5.3 → n ≥ 1 and ε ≥ 0; reason: inherited from Theorem 5.1 ('for all n ∈ N* and ε ≥ 0'), which the proposition serves
--   - encoding: lim_{q→0} → Tendsto … (𝓝[>] 0) …, the right limit; reason: the instance is defined for q ∈ (0, 1) only
--   - encoding: real expectations and ratios → lower integrals and ratios in [0, ∞] (ℝ≥0∞), constants embedded by ENNReal.ofReal; reason: all values are finite under InClass, so these are the real quantities
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Proposition 5.3, p. 12

import Mathlib
import Definitions.hex_9b.hex_3c.Def_ProphetLDP_V
import Definitions.hex_e1.hex_ef.Def_ProphetLDP_Wvec
import Definitions.hex_fa.hex_b4.Def_ProphetLDP_twoPoint

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace ProphetLDP

/-- **Proposition 5.3** (Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local
Differential Privacy*, arXiv:2606.21524v1, Proposition 5.3, p. 12, PDF 13).

"Consider the following sequence: `X^q_n = 1` a.s. and for `i ∈ [n − 1]`, `X^q_i = 1 + e^{−ε}(1−q)/q` with probability
`q`, `0` with probability `1 − q`. Then, `lim_{q→0} W_ε(X^q)/V(X^q) = e^ε/(n − 1 + e^ε)`."

**Formalization Note.** `n ∈ N*` and `ε ≥ 0` are inherited from Theorem 5.1, which this proposition
serves. `q → 0` is the right limit `q → 0⁺` (the instance needs `q ∈ (0, 1)`, which holds near `0⁺`).
`Xq ε n q` lists the laws of `X^q` (`Def_ProphetLDP_twoPoint`). The ratio is taken in `[0, ∞]`;
`V(X^q) ≥ 1 > 0` and both values are finite, so it is the real ratio. -/
theorem proposition_5_3 (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun q : ℝ => W ε (Xq ε n q) / V (Xq ε n q)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (Real.exp ε / ((n : ℝ) - 1 + Real.exp ε)))) := by sorry

end ProphetLDP
