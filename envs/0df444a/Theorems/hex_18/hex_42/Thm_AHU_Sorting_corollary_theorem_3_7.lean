-- Prove2me | Theorems.hex_18.hex_42.Thm_AHU_Sorting_corollary_theorem_3_7
-- name    : AHU.Sorting.corollary_theorem_3_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:56:09.691009+00:00
-- url     : https://prove2.me/theorems/18426dcd-89bf-5c5d-9727-b2d475e5a82d
-- title:
--   Corollary to Theorem 3.7 — every comparison sort makes at least c n log₂ n comparisons on average, for some c > 0
-- statement:
--   Every comparison sort makes at least $cn\log_2 n$ comparisons on average for some constant $c>0$: there is $c>0$ such that for every $n$, every decision tree that sorts $n$ elements, and every sequence of $n$ distinct elements whose $n!$ permutations are equally likely as inputs, the expected depth of the tree is at least $cn\log_2 n$.
--
--   Differences from the source:
--   - encoding: a comparison sort and its average number of comparisons → a decision tree that sorts $n$ elements and its expected depth under equally likely permutations of an injective $b$ : `Fin n → α`; reason: the book's model of §3.5 (p. 92), with the distinct elements of §3.3 (p. 86); same quantity.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Corollary to Theorem 3.7, p. 93

import Mathlib
import Definitions.hex_db.hex_81.Def_AHU_Sorting_DecisionTree
import Definitions.hex_8f.hex_c9.Def_AHU_Sorting_Sorts
import Definitions.hex_43.hex_c3.Def_AHU_Sorting_DecisionTree_expectedDepth

namespace AHU.Sorting

/-- **Corollary to Theorem 3.7** (Aho–Hopcroft–Ullman 1974, p. 93). Every comparison sort makes at
least `c n log₂ n` comparisons on average for some constant `c > 0`: one `c > 0` works for every
`n`, every decision tree sorting `n` elements and every sequence `b` of `n` distinct elements whose
`n!` permutations are equally likely. -/
theorem corollary_theorem_3_7 :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ T : DecisionTree n (Equiv.Perm (Fin n)), Sorts T →
      ∀ (α : Type) [LinearOrder α] (b : Fin n → α), Function.Injective b →
        c * (n : ℝ) * Real.logb 2 (n : ℝ) ≤ T.expectedDepth b := by sorry

end AHU.Sorting
