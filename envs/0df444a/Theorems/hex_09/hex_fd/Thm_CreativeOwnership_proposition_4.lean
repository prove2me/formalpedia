-- Prove2me | Theorems.hex_09.hex_fd.Thm_CreativeOwnership_proposition_4
-- name    : CreativeOwnership.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:14.261304+00:00
-- url     : https://prove2.me/theorems/09fdc2e0-983b-51d8-b90f-49c015cfc9cd
-- title:
--   Proposition 4 — monotonicity and stability of $p^{\mathcal A}_g$
-- statement:
--   For every generator $g$ on $\mathbb R^d$ and every collection $\mathcal A$ of protected works (corpora), the permissible set $p^{\mathcal A}_g(C) = g(C)\cap\bigcap_{A\in\mathcal A} g(C\setminus A)$ satisfies (1) $C\subseteq D \Rightarrow p^{\mathcal A}_g(C)\subseteq p^{\mathcal A}_g(D)$ and (2) $g(p^{\mathcal A}_g(C)) = p^{\mathcal A}_g(C)$, for all corpora $C, D$.
--
--   Differences from the source:
--   - reading: p^𝒜_g(C) := ⋂_{A∈𝒜} g(C∖A) (Definition 8, p. 24), so p^∅_g(C) = R^d → p^𝒜_g(C) := g(C) ∩ ⋂_{A∈𝒜} g(C∖A), so p^∅_g(C) = g(C); reason: same boundary convention as Definition 4 (prose on p. 12, proof on p. 32); identical for every nonempty 𝒜; the printed statement is also true at 𝒜 = ∅, so only the meaning of that degenerate case changes
--   - reading: a corpus is a (Borel measurable) subset of R^d and a generator maps corpora to corpora → a generator is a closure operator on all subsets of R^d (`ClosureOperator (Set (Creation d))`); reason: the paper applies g to sets it never shows to be Borel (p_g(C), conv(C)); a generator on Borel corpora extends to all subsets by g~(S) = ⋂{g(B) : B Borel, S ⊆ B}, which is again a closure operator, agrees with g on Borel corpora and keeps convex-valuedness
-- source:
--   arXiv:2602.12270v1, Proposition 4, p. 24 (PDF 24); Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1

import Mathlib
import Definitions.hex_b6.hex_53.Def_CreativeOwnership_Groups_Protected

namespace CreativeOwnership

/-- Proposition 4 (arXiv:2602.12270v1, pp. 24–25): for every generator `g` on `ℝ^d` and every
collection `𝒜` of protected works, (1) `C ⊆ D → p^𝒜_g(C) ⊆ p^𝒜_g(D)` and
(2) `g(p^𝒜_g(C)) = p^𝒜_g(C)`, for all corpora `C, D`. -/
theorem proposition_4 {d : ℕ} (g : Generator (Creation d)) (𝒜 : Set (Set (Creation d))) :
    (∀ C D : Set (Creation d), C ⊆ D →
        protectedPermissibleSet g 𝒜 C ⊆ protectedPermissibleSet g 𝒜 D) ∧
      ∀ C : Set (Creation d), g (protectedPermissibleSet g 𝒜 C) = protectedPermissibleSet g 𝒜 C := by sorry

end CreativeOwnership
