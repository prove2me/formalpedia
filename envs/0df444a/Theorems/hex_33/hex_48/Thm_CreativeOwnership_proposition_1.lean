-- Prove2me | Theorems.hex_33.hex_48.Thm_CreativeOwnership_proposition_1
-- name    : CreativeOwnership.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:28.958485+00:00
-- url     : https://prove2.me/theorems/334876b2-cbd9-57da-8549-055b766d07d5
-- title:
--   Proposition 1 — the permissible set is monotone and stable (corrected: $p_g(\emptyset) = g(\emptyset)$)
-- statement:
--   For every generator $g$ on $\mathbb R^d$, the permissible set $p_g(C) = g(C) \cap \bigcap_{c\in C} g(C\setminus\{c\})$ satisfies (1) monotonicity: $C \subseteq D$ implies $p_g(C) \subseteq p_g(D)$; (2) stability: $g(p_g(C)) = p_g(C)$, for all corpora $C, D \subseteq \mathbb R^d$.
--
--   Differences from the source:
--   - correction: p_g(C) := ⋂_{c∈C} g(C∖{c}) (Definition 4, p. 12), so p_g(∅) = R^d → p_g(C) := g(C) ∩ ⋂_{c∈C} g(C∖{c}), so p_g(∅) = g(∅); reason: boundary convention taken from the prose on p. 12 ('creations that can be generated under g from C, and that would still be generable…') and the proof of Proposition 3 on p. 32 ('p_g(C ∪ {c}) = g(C) ∩ ⋂…'); identical for every nonempty C. The printed definition makes the statement false at C = ∅: for g = g_conv, ∅ ⊆ {0} but p_g(∅) = R^d ⊄ p_g({0}) = conv(∅) = ∅, and c = 0 ∈ p_g(∅) while p_g(∅) = R^d ≠ p_g({0}) = ∅
--   - reading: a corpus is a (Borel measurable) subset of R^d and a generator maps corpora to corpora → a generator is a closure operator on all subsets of R^d (`ClosureOperator (Set (Creation d))`); reason: the paper applies g to sets it never shows to be Borel (p_g(C), conv(C)); a generator on Borel corpora extends to all subsets by g~(S) = ⋂{g(B) : B Borel, S ⊆ B}, which is again a closure operator, agrees with g on Borel corpora and keeps convex-valuedness
-- source:
--   arXiv:2602.12270v1, Proposition 1, p. 16 (PDF 16); Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1

import Mathlib
import Definitions.hex_76.hex_62.Def_CreativeOwnership_Core_Permissible

namespace CreativeOwnership

/-- Proposition 1 (arXiv:2602.12270v1, p. 16): for every generator `g` on `ℝ^d`, the permissible
set satisfies (1) monotonicity: `C ⊆ D → p_g(C) ⊆ p_g(D)`, and (2) stability:
`g(p_g(C)) = p_g(C)`, for all corpora `C, D`. -/
theorem proposition_1 {d : ℕ} (g : Generator (Creation d)) :
    (∀ C D : Set (Creation d), C ⊆ D → permissibleSet g C ⊆ permissibleSet g D) ∧
      ∀ C : Set (Creation d), g (permissibleSet g C) = permissibleSet g C := by sorry

end CreativeOwnership
