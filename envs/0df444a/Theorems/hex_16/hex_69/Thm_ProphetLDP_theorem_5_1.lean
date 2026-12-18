-- Prove2me | Theorems.hex_16.hex_69.Thm_ProphetLDP_theorem_5_1
-- name    : ProphetLDP.theorem_5_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:19:57.930909+00:00
-- url     : https://prove2.me/theorems/16692ad8-fe1c-507c-81f2-4e7349dd5b18
-- title:
--   Theorem 5.1 — tight ratio against the non-private online optimum: inf W_ε/V = e^ε/(n−1+e^ε)
-- statement:
--   For every $n\ge1$ and $\varepsilon\ge0$,
--   $$\inf_{X\in\mathcal C_n}\frac{\mathcal W_\varepsilon(X)}{\mathcal V(X)}=\frac{e^\varepsilon}{n-1+e^\varepsilon},$$
--   the infimum over instances with $\mathcal V(X)>0$.
--
--   Differences from the source:
--   - reading: C_n: 'positive' independent random variables with finite expectation (p. 7) → InClass F: independent (product law) non-negative values, laws on ℝ≥0 with finite mean; reason: Table 1 (p. 4) says non-negative, the proofs take infima over Δ(R+) (PDF 30) and every extremal instance takes the value 0
--   - encoding: inf_{X ∈ C_n} W_ε(X)/V(X) → ratioInf n (W ε) V: infimum over InClass F with V F ≠ 0 of the [0, ∞] ratio; reason: the ratio is defined only when V(X) > 0; V(X) = 0 only when every X_i = 0 a.s.
--   - encoding: real expectations and ratios → lower integrals and ratios in [0, ∞] (ℝ≥0∞), constants embedded by ENNReal.ofReal; reason: all values are finite under InClass, so these are the real quantities
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Theorem 5.1, p. 12

import Mathlib
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
import Definitions.hex_9b.hex_3c.Def_ProphetLDP_V
import Definitions.hex_e1.hex_ef.Def_ProphetLDP_Wvec

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-- **Theorem 5.1** (Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local
Differential Privacy*, arXiv:2606.21524v1, Theorem 5.1, p. 12, PDF 13).

"For all `n ∈ N*` and `ε ≥ 0`, `inf_{X∈C_n} W^{(n)}_ε(X)/V(X) = e^ε/(n − 1 + e^ε)` (17)."

**Formalization Note.** `ratioInf n (W ε) V` is `inf_{X ∈ C_n} W_ε(X)/V(X)` over the instances with
`V(X) ≠ 0` (the ratio is undefined when every `X_i = 0` a.s., the only case with `V(X) = 0`). -/
theorem theorem_5_1 (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) (hn : 1 ≤ n) :
    ratioInf n (W ε) V = ENNReal.ofReal (Real.exp ε / ((n : ℝ) - 1 + Real.exp ε)) := by sorry

end ProphetLDP
