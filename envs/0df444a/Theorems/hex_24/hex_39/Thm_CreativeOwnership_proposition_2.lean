-- Prove2me | Theorems.hex_24.hex_39.Thm_CreativeOwnership_proposition_2
-- name    : CreativeOwnership.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:56.896337+00:00
-- url     : https://prove2.me/theorems/2439d93d-fad8-55be-b56a-32ccbc15fc3c
-- title:
--   Proposition 2 — $|C| \ge R(g)$ forces a nonempty permissible set
-- statement:
--   Let $g$ be a generator on $\mathbb R^d$ whose Radon number $R(g)$ (the least $k\in\mathbb N$ such that every corpus of size at least $k$ contains disjoint nonempty $A, B$ with $g(A)\cap g(B) \ne \emptyset$) is finite. Then every corpus $C$, finite or infinite, with $|C| \ge R(g)$ has $p_g(C) \ne \emptyset$.
--
--   Differences from the source:
--   - reading: If |C| ≥ R(g) (with R(g) = ∞ when no k exists) → radonNumber g ≠ ⊤ and radonNumber g ≤ C.encard; reason: the convention R(g) = ∞ makes the hypothesis unsatisfiable by design when no k exists; with Set.encard an infinite corpus has size ⊤ ≥ ∞, and then the statement would be false (the identity generator has R = ∞ and p_id(C) = ∅ for every nonempty C), so the case R(g) = ∞ is excluded explicitly
--   - encoding: p_g(C) := ⋂_{c∈C} g(C∖{c}) (Definition 4, p. 12) → p_g(C) := g(C) ∩ ⋂_{c∈C} g(C∖{c}); reason: the two agree on every nonempty corpus, and this statement only evaluates p_g on nonempty corpora (or only at n = 0, which does not affect a limit)
--   - reading: a corpus is a (Borel measurable) subset of R^d and a generator maps corpora to corpora → a generator is a closure operator on all subsets of R^d (`ClosureOperator (Set (Creation d))`); reason: the paper applies g to sets it never shows to be Borel (p_g(C), conv(C)); a generator on Borel corpora extends to all subsets by g~(S) = ⋂{g(B) : B Borel, S ⊆ B}, which is again a closure operator, agrees with g on Borel corpora and keeps convex-valuedness
-- source:
--   arXiv:2602.12270v1, Proposition 2, p. 17 (PDF 17); Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1

import Mathlib
import Definitions.hex_76.hex_62.Def_CreativeOwnership_Core_Permissible
import Definitions.hex_0e.hex_28.Def_CreativeOwnership_Radon_Number

namespace CreativeOwnership

/-- Proposition 2 (arXiv:2602.12270v1, p. 17): for every generator `g` on `ℝ^d` whose Radon number
`R(g)` is finite, every corpus `C` (finite or infinite) with `|C| ≥ R(g)` has a nonempty permissible
set. -/
theorem proposition_2 {d : ℕ} (g : Generator (Creation d)) (C : Set (Creation d))
    (hR : radonNumber g ≠ ⊤) (hC : radonNumber g ≤ C.encard) :
    (permissibleSet g C).Nonempty := by sorry

end CreativeOwnership
