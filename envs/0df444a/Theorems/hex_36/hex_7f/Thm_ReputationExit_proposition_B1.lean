-- Prove2me | Theorems.hex_36.hex_7f.Thm_ReputationExit_proposition_B1
-- name    : ReputationExit.proposition_B1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:39.303149+00:00
-- url     : https://prove2.me/theorems/367f6aca-0020-559c-b796-642532815053
-- title:
--   Proposition B.1 (Patience Effect) — Stackelberg actions increase with patience
-- statement:
--   Assume the standing assumptions and Assumption 4. For $0<\delta_1\le\delta_2<1$, $c^*(\delta_1)\le c^*(\delta_2)$ in the strong set order on $\mathbb R$.
--
--   Differences from the source:
--   - encoding: "c* is increasing (in the strong set order) in delta" → for discount factors 0 < delta1 <= delta2 < 1, StrongSetLE (c*(delta1)) (c*(delta2)) on subsets of R; reason: Appendix B discount factors lie in (0,1); the whole correspondence is compared, not a selection
--   - generalization: the standing Assumptions 1 and 2 and connectedness of N(beta c*) (pp. 7, 8, 11) → not assumed; reason: the patience effect concerns only c*(delta) and its proof (pp. 40-41) uses only Assumption 4 and Lemma B.2; the Lean claim specializes to the printed one
-- source:
--   arXiv:2404.18884v8, Proposition B.1, p. 39

import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted

set_option autoImplicit false

namespace ReputationExit

open Set

/-- Luo, arXiv:2404.18884v8, Proposition B.1 (Patience Effect), p. 39: under Assumption 4,
`c*(δ)` is increasing in `δ` in the strong set order. -/
theorem proposition_B1 {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (h4 : G.toEnv.Assumption4) :
    ∀ δ₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ δ₂ ∈ Set.Ioo (0 : ℝ) 1, δ₁ ≤ δ₂ →
      StrongSetLE (G.toEnv.stackelbergSet δ₁) (G.toEnv.stackelbergSet δ₂) := by sorry

end ReputationExit
