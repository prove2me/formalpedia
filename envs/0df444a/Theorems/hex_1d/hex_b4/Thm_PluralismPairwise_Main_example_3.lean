-- Prove2me | Theorems.hex_1d.hex_b4.Thm_PluralismPairwise_Main_example_3
-- name    : PluralismPairwise.Main.example_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:11.274048+00:00
-- url     : https://prove2.me/theorems/1db46f7b-6d84-5584-8ddd-2a8189235f83
-- title:
--   Example 3 — erasure selects a high-regret rule (corrected: worst regret)
-- statement:
--   For $0<\varepsilon<1/2$ in the explicit two-input allocation instance, family utility is perfectly separable, the family-only model is a perfect separable rationalization of the egalitarian/family model, and every perfect separable rationalization uniquely maximizes at $F^{aa}$. The true utilities are $U(F^{ab})=U(F^{ba})=1-\varepsilon/2$, $U(F^{aa})=\varepsilon$, and $U(F^{bb})=0$. Thus the selected rule has regret $1-3\varepsilon/2$, while the largest regret is $1-\varepsilon/2$ at $F^{bb}$.
--
--   Differences from the source:
--   - correction: the main text says the worst regret is $1-\varepsilon$ → Lean states $1-\varepsilon/2$; reason: Appendix B.4 computes $U(F^{ab})-U(F^{bb})=1-\varepsilon/2$, and the displayed utilities verify it
--   - encoding: the source names recipients and rules by superscripts → Lean uses `Fin 2` inputs and outputs with four named rule constants; reason: this is the exact concrete instance
-- source:
--   arXiv:2607.02672v2, Example 3 and Appendix B.4, pp. 19 and 47 (PDF 20 and 48)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Example 3 and Appendix B.4, pp. 19 and 47
(PDF 20 and 48). The final worst regret uses the appendix's corrected value. -/
theorem example_3 (epsilon : ℝ) (heps : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h : LinkFunction) (phi : RuleAggregator BinaryRule)
    (hperm : PermutationInvariant phi) (hunanimous : Unanimous phi) :
    PerfectlySeparableModel familyModel ∧
    IsPerfectSeparableRationalization h phi (example3Model epsilon) familyModel ∧
    (∀ (I' : Type) (_ : Fintype I') (M' : PriorityModel I' BinaryRule),
      IsPerfectSeparableRationalization h phi (example3Model epsilon) M' →
      argMaxOn Set.univ (aggregateUtility M') = {Faa}) ∧
    aggregateUtility (example3Model epsilon) Fab = 1 - epsilon / 2 ∧
    aggregateUtility (example3Model epsilon) Fba = 1 - epsilon / 2 ∧
    aggregateUtility (example3Model epsilon) Faa = epsilon ∧
    aggregateUtility (example3Model epsilon) Fbb = 0 ∧
    regret (example3Model epsilon) Faa = 1 - 3 * epsilon / 2 ∧
    regret (example3Model epsilon) Fbb = 1 - epsilon / 2 ∧
    (∀ F, regret (example3Model epsilon) F ≤ regret (example3Model epsilon) Fbb) := by sorry

end PluralismPairwise.Main
