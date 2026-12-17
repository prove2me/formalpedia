-- Prove2me | Theorems.hex_3c.hex_3f.Thm_ProphetLDP_proposition_5_6
-- name    : ProphetLDP.proposition_5_6
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:19:39.18225+00:00
-- url     : https://prove2.me/theorems/3c3fba63-9c3e-5605-b11f-1ae9697e2afa
-- title:
--   Proposition 5.6 — bounds against the non-private prophet: 1/n ∨ e^ε/(2e^ε−2+2n) ≤ inf W_ε/M ≤ e^ε/(2e^ε−2+n)
-- statement:
--   For $n\ge2$ and $\varepsilon\ge0$,
--   $$\max\Big(\frac1n,\ \frac{e^\varepsilon}{2e^\varepsilon-2+2n}\Big)\ \le\ \inf_{X\in\mathcal C_n}\frac{\mathcal W_\varepsilon(X)}{\mathcal M(X)}\ \le\ \frac{e^\varepsilon}{2e^\varepsilon-2+n}.$$
--
--   Differences from the source:
--   - reading: C_n: 'positive' independent random variables with finite expectation (p. 7) → InClass F: independent (product law) non-negative values, laws on ℝ≥0 with finite mean; reason: Table 1 (p. 4) says non-negative, the proofs take infima over Δ(R+) (PDF 30) and every extremal instance takes the value 0
--   - encoding: inf_{X ∈ C_n} W_ε(X)/M(X) → ratioInf n (W ε) M: infimum over InClass F with M F ≠ 0 of the [0, ∞] ratio; reason: the ratio is defined only when M(X) > 0; M(X) = 0 only when every X_i = 0 a.s.
--   - encoding: 1/n ∨ e^ε/(2e^ε − 2 + 2n) → max (1/n) (e^ε/(2e^ε − 2 + 2n)); reason: ∨ is the maximum
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Proposition 5.6, p. 13

import Mathlib
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
import Definitions.hex_9b.hex_3c.Def_ProphetLDP_V
import Definitions.hex_e1.hex_ef.Def_ProphetLDP_Wvec

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-- **Proposition 5.6** (Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local
Differential Privacy*, arXiv:2606.21524v1, Proposition 5.6, p. 13, PDF 14).

"For `n ≥ 2` and `ε ≥ 0`, we have `1/n ∨ e^ε/(2e^ε − 2 + 2n) ≤ inf_{X∈C_n} W_ε(X)/M(X) ≤ e^ε/(2e^ε − 2 + n)`."

**Formalization Note.** `∨` is `max`. `ratioInf n (W ε) M` is `inf_{X ∈ C_n} W_ε(X)/M(X)` over the
instances with `M(X) ≠ 0`. Both bounds are stated. -/
theorem proposition_5_6 (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) (hn : 2 ≤ n) :
    ENNReal.ofReal (max (1 / (n : ℝ)) (Real.exp ε / (2 * Real.exp ε - 2 + 2 * n))) ≤
        ratioInf n (W ε) M ∧
      ratioInf n (W ε) M ≤ ENNReal.ofReal (Real.exp ε / (2 * Real.exp ε - 2 + n)) := by sorry

end ProphetLDP
