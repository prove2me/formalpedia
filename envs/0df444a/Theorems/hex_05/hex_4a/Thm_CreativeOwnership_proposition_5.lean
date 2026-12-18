-- Prove2me | Theorems.hex_05.hex_4a.Thm_CreativeOwnership_proposition_5
-- name    : CreativeOwnership.proposition_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:08.874019+00:00
-- url     : https://prove2.me/theorems/054a0cc7-7d1f-547a-bdf0-88cc20cca08d
-- title:
--   Proposition 5 — richer collections have smaller permissible sets
-- statement:
--   For every generator $g$ on $\mathbb R^d$ and corpus $C$: if the collection $\mathcal A$ is richer than $\mathcal B$ (every $B\in\mathcal B$ lies in some $A\in\mathcal A$), then $p^{\mathcal A}_g(C)\subseteq p^{\mathcal B}_g(C)$.
--
--   Differences from the source:
--   - reading: p^𝒜_g(C) := ⋂_{A∈𝒜} g(C∖A) (Definition 8, p. 24), so p^∅_g(C) = R^d → p^𝒜_g(C) := g(C) ∩ ⋂_{A∈𝒜} g(C∖A), so p^∅_g(C) = g(C); reason: same boundary convention as Definition 4 (prose on p. 12, proof on p. 32); identical for every nonempty 𝒜; the printed statement is also true at 𝒜 = ∅, so only the meaning of that degenerate case changes
--   - reading: a corpus is a (Borel measurable) subset of R^d and a generator maps corpora to corpora → a generator is a closure operator on all subsets of R^d (`ClosureOperator (Set (Creation d))`); reason: the paper applies g to sets it never shows to be Borel (p_g(C), conv(C)); a generator on Borel corpora extends to all subsets by g~(S) = ⋂{g(B) : B Borel, S ⊆ B}, which is again a closure operator, agrees with g on Borel corpora and keeps convex-valuedness
-- source:
--   arXiv:2602.12270v1, Proposition 5, p. 25 (PDF 25); Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1

import Mathlib
import Definitions.hex_b6.hex_53.Def_CreativeOwnership_Groups_Protected

namespace CreativeOwnership

/-- Proposition 5 (arXiv:2602.12270v1, p. 25): for every generator `g` on `ℝ^d` and corpus `C`, if
a collection `𝒜` of protected works is richer than a collection `ℬ`, then
`p^𝒜_g(C) ⊆ p^ℬ_g(C)`. -/
theorem proposition_5 {d : ℕ} (g : Generator (Creation d)) (C : Set (Creation d))
    (𝒜 ℬ : Set (Set (Creation d))) (h : IsRicher 𝒜 ℬ) :
    protectedPermissibleSet g 𝒜 C ⊆ protectedPermissibleSet g ℬ C := by sorry

end CreativeOwnership
