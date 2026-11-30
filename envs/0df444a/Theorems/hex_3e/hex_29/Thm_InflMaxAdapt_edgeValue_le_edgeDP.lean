-- Prove2me | Theorems.hex_3e.hex_29.Thm_InflMaxAdapt_edgeValue_le_edgeDP
-- name    : InflMaxAdapt.edgeValue_le_edgeDP
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:11:59.077707+00:00
-- url     : https://prove2.me/theorems/3e29b68a-5850-565b-b5d3-d0086178bfb1
-- title:
--   Adaptive policies are bounded by the dynamic program (edge model)
-- statement:
--   Let $V$ be finite, $q$ edge probabilities in $[0,1]$ on unordered pairs, and let $\pi$ be an adaptive policy with budget $k$ in the undirected-edge model (external randomness $\omega\sim\mu$ independent of the live edges, measurable decision rules, the $i$-th seed chosen from $\omega$ and the cascades of the earlier seeds). Then
--   $$\mathbb E\big[|C(\{v_1,\dots,v_k\})|\big]\le \mathrm{DP}^{\mathrm{edge}}_k(\emptyset).$$
--
--   As in the arc model, the observations after $i$ seeds depend only on the edges meeting the active set $W_i$, while future activations only use edges disjoint from $W_i$, which are fresh. This is used in footnote 3 of the source.
-- source:
--   de Azevedo–Hennebelle, Adaptivity Gaps for Influence Maximization: Percolation and Depletion (STOC 2027 submission), Section 2, footnote 3 (printed p.5)

import Mathlib
import Definitions.hex_5a.hex_b2.Def_InflMaxAdapt_DP
import Definitions.hex_1d.hex_be.Def_InflMaxAdapt_edgeValue
import Definitions.hex_7a.hex_e8.Def_InflMaxAdapt_Policy_IsMeasurable

open MeasureTheory

namespace InflMaxAdapt

/-- Every measurable adaptive policy with budget `k` in the undirected-edge model has expected
influence at most the dynamic-programming value `edgeDP q k ∅`. -/
theorem edgeValue_le_edgeDP {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} (π : Policy V k Ω) (hπ : π.IsMeasurable) :
    edgeValue q μ π ≤ edgeDP q k ∅ := by sorry

end InflMaxAdapt
