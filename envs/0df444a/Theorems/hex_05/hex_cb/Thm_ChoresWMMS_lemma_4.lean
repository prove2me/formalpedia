-- Prove2me | Theorems.hex_05.hex_cb.Thm_ChoresWMMS_lemma_4
-- name    : ChoresWMMS.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:10.453562+00:00
-- url     : https://prove2.me/theorems/05cb79a1-f098-5dfb-a184-2d1e4418d228
-- title:
--   Lemma 4 — every two-agent instance has an f(α)-WMMS allocation
-- statement:
--   For every $\alpha\ge1$ and every valid two-agent instance with $w_1/w_2=\alpha$ (any finite item set) there is an allocation $(X_1,X_2)$ with $v_i(X_i)\le f(\alpha)\,\mathrm{WMMS}_i$ for $i=1,2$, where $f$ is the piecewise function of Theorem 6.
--
--   Differences from the source:
--   - encoding: max{v_1(X_1)/WMMS_1, v_2(X_2)/WMMS_2} ≤ f(α) → v_i(X_i) ≤ f(α) · WMMS_i for i = 1, 2 (IsApproxWMMS); reason: equivalent when WMMS_i > 0; when WMMS_i = 0 the paper's ratio is 0/0 and Lean's x/0 = 0 would make the ratio form vacuous; the multiplicative form is the definition of opt on p. 18
--   - reading: f(α), defined on p. 18 as a maximum → the piecewise function displayed in Theorem 6 (twoAgentFormula); reason: Lemmas 3 and 4 are the two halves of Theorem 6
--   - generalization: normalized weights → any positive weights with w_1 = α w_2; reason: WMMS is invariant under scaling the weights (p. 5); normalized weights are a special case
--   - encoding: agents a_1..a_n and items e_1..e_m; an allocation is an n-partition of M → a nonempty finite agent type N and a finite item type M; an allocation is a map A : M → N with bundles A_j = A⁻¹(j); reason: the same complete partitions with empty bundles allowed; the paper's N is nonempty
-- source:
--   arXiv:2510.06581v2, Lemma 4, p. 21 (proof in Appendix D.1, pp. 35-37)

import Definitions.hex_68.hex_23.Def_ChoresWMMS_TwoAgent

namespace ChoresWMMS

/-- Lemma 4 (arXiv:2510.06581v2, p. 21): for every `α ≥ 1` and every two-agent instance with
`w_1/w_2 = α` there is an allocation with `v_i(X_i) ≤ f(α) · WMMS_i` for `i = 1, 2`, `f` the
piecewise function of Theorem 6 (the paper's `max {v_i(X_i)/WMMS_i} ≤ f(α)` in multiplicative
form). -/
theorem lemma_4 (α : ℝ) (hα : 1 ≤ α) {M : Type} [Fintype M] [DecidableEq M]
    (I : Instance (Fin 2) M) (hI : I.Valid) (hw : I.w 0 = α * I.w 1) :
    ∃ A : M → Fin 2, IsApproxWMMS I (twoAgentFormula α) A := by sorry

end ChoresWMMS
