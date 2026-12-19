-- Prove2me | Theorems.hex_3f.hex_61.Thm_AutobidInapprox_label_gadget_seq_revenue_bound
-- name    : AutobidInapprox.label_gadget_seq_revenue_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:10:18.428732+00:00
-- url     : https://prove2.me/theorems/3f617adb-99cb-53f0-abd9-a9544d6e254b
-- title:
--   Label gadget revenue along a sequence is at most $\eta(|\Sigma|M+K)+|\Sigma|\beta$
-- statement:
--   This theorem bounds the revenue collected from one label assignment gadget along any sequence satisfying Definition 4.1. It is the per-gadget form of the first term $\eta\,d(|\Sigma|M+K)$ of the revenue bound (16) in the proof of Theorem 4.5.
--
--   The label assignment gadget (equation (5), Table 1) has $n=|\Sigma|$ label autobidders and $n+1$ items: item $\sigma'$ for each label, and one shared item. Autobidder $\sigma$ values item $\sigma'$ at $\eta M$ if $\sigma=\sigma'$ and at $\eta$ otherwise, and values the shared item at $\eta K$.
--
--   **Statement.** Let $\eta\ge0$ and $M\ge1$. For every second-price sequence $(m^{(t)},x^{(t)})_{t\in[T]}$ of the gadget that satisfies the $\beta$-approximate time-average RoS constraints (Definition 4.1),
--   $$
--   \frac1T\sum_{t=1}^{T}\mathrm{Revenue}(m^{(t)}) \le \eta\,(nM+K) + n\beta .
--   $$
--
--   The quantity $\eta(nM+K)$ is the total value of the gadget's items, each going to its highest-value bidder. The additive term $n\beta$ accounts for the RoS slack of the $n$ label autobidders. With the choice $\beta=\eta M$ made in the proof of Theorem 4.5 it is at most $\eta nM$. It therefore changes the constant in the final bound $3\delta|\mathcal C|+\mathrm{OPT}(\mathcal C)$ but not the conclusion.
--
--   **Formalization Note** The gadget is `labelGadget L η M K`. The bound follows from Definition 4.1 without any further assumption on the multipliers.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.5 (p. 32, first term of (16)), Definition 4.1 (pp. 18-19), label assignment gadget equation (5) and Table 1 (p. 12)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Revenue of the label assignment gadget along a sequence** (arXiv:2602.09110v1, proof of
Theorem 4.5, p. 32, first term `η(|Σ|M + K)` per gadget in (16)). In any second-price sequence
satisfying the `β`-approximate time-average RoS constraints (Definition 4.1) of the label assignment
gadget with `n = |Σ|` labels, the average revenue is at most `η(nM + K) + nβ`. -/
theorem label_gadget_seq_revenue_bound (L : Type) [Fintype L] (η M K : ℝ) (hη : 0 ≤ η)
    (hM : 1 ≤ M) (T : ℕ) (β : ℝ) (m : ℕ → L → ℝ) (x : ℕ → L → Option L → ℝ)
    (h : (labelGadget L η M K).IsSecondPriceSeq T β m x) :
    (labelGadget L η M K).seqRevenue T m x ≤
      η * ((Fintype.card L : ℝ) * M + K) + (Fintype.card L : ℝ) * β := by
  sorry

end AutobidInapprox
