-- Prove2me | Theorems.hex_0a.hex_19.Thm_CreativeOwnership_corollary_2
-- name    : CreativeOwnership.corollary_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:16.666558+00:00
-- url     : https://prove2.me/theorems/0a19469e-f67b-5797-9489-6e268f05a7eb
-- title:
--   Corollary 2 — superadditivity of group violations
-- statement:
--   For every generator $g$ on $\mathbb R^d$, corpus $C$ and protected sets (corpora) $A, B$: $v^{\{A,B\}}_g(C)\subseteq v^{\{A\cup B\}}_g(C)$, where $v^{\mathcal A}_g(C) = g(C)\setminus p^{\mathcal A}_g(C)$. The inclusion can be strict: for every $d\ge1$ there are a corpus $C$ and sets $A, B$ for which it is strict under the convex hull generator.
--
--   Differences from the source:
--   - encoding: p^𝒜_g(C) := ⋂_{A∈𝒜} g(C∖A) → p^𝒜_g(C) := g(C) ∩ ⋂_{A∈𝒜} g(C∖A); reason: the collections {A, B} and {A ∪ B} are nonempty, where both definitions agree
--   - reading: 'with strict inclusion possible' → for every d ≥ 1, an instance with g = g_conv on R^d; reason: the claim is existential and the paper gives no witness; g_conv witnesses it in every d ≥ 1 (C = {0, e_1, 2e_1}, A = {0}, B = {e_1}); d = 0 is not claimed
--   - reading: a corpus is a (Borel measurable) subset of R^d and a generator maps corpora to corpora → a generator is a closure operator on all subsets of R^d (`ClosureOperator (Set (Creation d))`); reason: the paper applies g to sets it never shows to be Borel (p_g(C), conv(C)); a generator on Borel corpora extends to all subsets by g~(S) = ⋂{g(B) : B Borel, S ⊆ B}, which is again a closure operator, agrees with g on Borel corpora and keeps convex-valuedness
-- source:
--   arXiv:2602.12270v1, Corollary 2, p. 25 (PDF 25); Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1

import Mathlib
import Definitions.hex_b6.hex_53.Def_CreativeOwnership_Groups_Protected

namespace CreativeOwnership

/-- Corollary 2 (Superadditivity; arXiv:2602.12270v1, p. 25): for every generator `g` on `ℝ^d`,
corpus `C` and protected sets (corpora) `A, B`, `v^{A,B}_g(C) ⊆ v^{A ∪ B}_g(C)`; and ("with strict
inclusion possible") for every `d ≥ 1` the convex hull generator, some corpus `C` and some
`A, B` give a strict inclusion. -/
theorem corollary_2 (d : ℕ) :
    (∀ (g : Generator (Creation d)) (C A B : Set (Creation d)),
      protectedViolationSet g {A, B} C ⊆ protectedViolationSet g {A ∪ B} C) ∧
    (1 ≤ d → ∃ C A B : Set (Creation d),
      protectedViolationSet (gConv (Creation d)) {A, B} C ⊂
        protectedViolationSet (gConv (Creation d)) {A ∪ B} C) := by sorry

end CreativeOwnership
