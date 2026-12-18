-- Prove2me | Theorems.hex_28.hex_a2.Thm_AnonPricingLarge_lemma_1
-- name    : AnonPricingLarge.lemma_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:08.114308+00:00
-- url     : https://prove2.me/theorems/28a20836-7c6f-5cf8-a599-1276530bee0b
-- title:
--   Lemma 1 — for triangular instances $\mathrm{OPT}(F)=\mathrm{SPP}(F)$
-- statement:
--   **Lemma 1.** For every $k\ge1$ and every finite instance of triangular distributions $F_i=\mathrm{Tri}_{r_i,q_i}$ ($r_i>0$, $q_i\in[0,1]$), the optimal revenue over IC, IR $k$-unit mechanisms equals the optimal sequential posted-pricing revenue: $\mathrm{OPT}_k(F)=\mathrm{SPP}_k(F)$.
--
--   Differences from the source:
--   - reading: 'the revenue-optimal mechanism is sequential posted pricing' → OPT_k(F) = SPP_k(F) (equality of the optimal revenues); reason: the statement is about revenues; the optimum need not be attained when some q_i = 0, so the claim is read on the suprema
--   - encoding: max_F OPT(F)/AP(F), AP(F) = max_p AP(p,F), OPT(F) = max over IC, IR mechanisms → suprema in [0, ∞] (ℝ≥0∞); the ratio is the ℝ≥0∞ quotient; reason: Lean convention for a maximum that need not be attained; same value whenever the maximum exists
--   - encoding: n agents with independent values v_i ∈ ℝ_+, v_i ∼ F_i; revelation mechanisms x : ℝ^n → [0,1]^n, Σ_i x_i ≤ k, p : ℝ^n → ℝ^n with interim IC and IR for any values v_i, v'_i → agents Fin n; F_i : ProbabilityMeasure ℝ with no mass on (−∞, 0); measurable mechanisms with integrable payments; IC and IR for all values v_i, v'_i ≥ 0, interim expectations as integrals over the product prior; reason: Lean conventions under which the paper's expectations exist; values are in ℝ_+ by the model (p. 4)
--   - reading: take-it-or-leave-it offers at price p (p. 5); acceptance at a tie not specified → an agent buys iff v_i ≥ price; reason: matches the quantile convention q(v) = Pr[z ≥ v] (p. 5) and makes a triangular atom sell at its monopoly price; AP(F) and SPP(F) are suprema and are unaffected
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Lemma 1, p. 8

import Mathlib
import Definitions.hex_01.hex_75.Def_AnonPricingLarge_triLaw
import Definitions.hex_d6.hex_ba.Def_AnonPricingLarge_OPT
import Definitions.hex_7d.hex_47.Def_AnonPricingLarge_SPP

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnonPricingLarge

/-- **Lemma 1 (for triangular instances, sequential posted pricing is optimal).** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Lemma 1,
p. 8: "For triangular distributions, the revenue-optimal mechanism is sequential posted pricing."

For every `k ≥ 1` and every finite instance of triangular laws `F_i = Tri_{r_i, q_i}` (`r_i > 0`, `q_i ∈ [0, 1]`), the
`k`-unit optimal revenue equals the optimal sequential posted-pricing revenue: `OPT_k(F) = SPP_k(F)`.

**Formalization Note.** "The revenue-optimal mechanism is sequential posted pricing" is read as equality of the
two optimal revenues (suprema in `[0, ∞]`); laws with `q_i = 0` are allowed (footnote 2). -/
theorem lemma_1 (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (F : Fin n → ProbabilityMeasure ℝ) (r q : Fin n → ℝ)
    (hr : ∀ i, 0 < r i) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (hF : ∀ i, (F i : Measure ℝ) = triLaw (r i) (q i)) :
    OPT k F = SPP k F := by sorry

end AnonPricingLarge
