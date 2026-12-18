-- Prove2me | Theorems.hex_02.hex_b3.Thm_ProphetLDP_proposition_4_2
-- name    : ProphetLDP.proposition_4_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:19:21.05456+00:00
-- url     : https://prove2.me/theorems/02b39d40-5c89-5aed-af53-e2a8c0999c64
-- title:
--   Proposition 4.2 — two-point (binary) ε-LDP mechanisms suffice for the one-step objective J_w
-- statement:
--   Let $\varepsilon\ge0$, $X\sim F$ a non-negative value with finite mean, and $w\ge0$. For every $\varepsilon$-LDP mechanism $Q$ (any measurable output space) there is a binary $\varepsilon$-LDP mechanism $\tilde Q$ (reports in $\{0,1\}$) with
--   $$J_w(\tilde Q)=J_w(Q),\qquad J_w(Q)=\mathbb E[\max(\mathbb E[X\mid Z],w)].$$
--
--   Differences from the source:
--   - reading: C_n: 'positive' independent random variables with finite expectation (p. 7) → InClass F: independent (product law) non-negative values, laws on ℝ≥0 with finite mean; reason: Table 1 (p. 4) says non-negative, the proofs take infima over Δ(R+) (PDF 30) and every extremal instance takes the value 0
--   - encoding: Q̃ ∈ Q_{ε,B}, Range(Q̃) = {0, 1} → Qt : Kernel ℝ≥0 Bool with IsLDP ε Qt (true is the report 1); reason: Lean type for {0,1}; constant reports belong to Q_{ε,B} as in eq. (14)
--   - encoding: real expectations and ratios → lower integrals and ratios in [0, ∞] (ℝ≥0∞), constants embedded by ENNReal.ofReal; reason: all values are finite under InClass, so these are the real quantities
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Proposition 4.2, p. 9

import Mathlib
import Definitions.hex_8a.hex_43.Def_ProphetLDP_IsLDP
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
import Definitions.hex_d2.hex_91.Def_ProphetLDP_J

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-- **Proposition 4.2 (Two-point mechanisms suffice)** (Azize, Molina, Richard and Perchet,
*Prophet Inequalities under Local Differential Privacy*, arXiv:2606.21524v1, Proposition 4.2, p. 9,
PDF 10).

"For any `ε`-LDP mechanism `Q ∈ Q_ε`, there exists a binary `ε`-LDP mechanism `Q̃ ∈ Q_{ε,B}` such that
`J_w(Q) = J_w(Q̃)`."

**Formalization Note.** `X ∼ F` with `F` a value law (non-negative, finite mean), `w ≥ 0`
(`w : ℝ≥0`), `ε ≥ 0` (§3.3). `Q` has an arbitrary measurable output space `Ω`; a binary mechanism is
an `ε`-LDP kernel into `Bool` (`Q_{ε,B}`). `J F Q w = E[max(E[X | Z], w)]` (eq. (12)). -/
theorem proposition_4_2 (ε : ℝ) (hε : 0 ≤ ε) (F : Measure ℝ≥0) (hF : IsValueLaw F) (w : ℝ≥0)
    {Ω : Type*} [MeasurableSpace Ω] (Q : Kernel ℝ≥0 Ω) (hQ : IsLDP ε Q) :
    ∃ Qt : Kernel ℝ≥0 Bool, IsLDP ε Qt ∧ J F Qt (w : ℝ≥0∞) = J F Q (w : ℝ≥0∞) := by sorry

end ProphetLDP
