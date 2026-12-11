-- Prove2me | Theorems.hex_21.hex_21.Thm_AHU_Sorting_theorem_3_10
-- name    : AHU.Sorting.theorem_3_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:56:24.13099+00:00
-- url     : https://prove2.me/theorems/2121898d-8108-56f8-a88e-bb6d6fd64d9d
-- title:
--   Theorem 3.10 — every leaf of a k-th-smallest selection tree has depth at least n − 1 (corrected: leaves reached by some input)
-- statement:
--   If $T$ is a decision tree that selects the $k$th smallest element in a set $S$ of $n$ distinct elements, then every leaf of $T$ that is reached by some input of $n$ distinct elements has depth at least $n-1$.
--
--   Differences from the source:
--   - correction: every leaf of $T$ has depth at least $n-1$ → every leaf reached by some input of $n$ distinct elements has depth at least $n-1$; reason: the proof (p. 101) applies Lemma 3.3 to the path of the leaf, which requires the path to be followed by an input, and the statement as printed is false for unreachable leaves: for $n=4$, $k=1$, the tree comparing $a_1:a_2$ and, on the left, $a_2:a_1$ has an unreachable leaf at depth $2<3$ under the left-left branch while its other branches complete a correct minimum search (DISPROOF.md); the book's own proof of Theorem 3.7 (p. 93) removes such leaves; excluded cases: unreachable leaves only.
--   - encoding: a leaf → its root-to-leaf path $p$ with output $m$, depth = length of $p$; indices `Fin n`; reason: leaves correspond one-to-one to root-to-leaf paths; same instances.
--   - generalization: the trees of §3.7, in which no element is compared to itself (p. 100) → decision trees that may also compare an element with itself (such a comparison always branches right and adds nothing to $R_p$); reason: Lean convention of `AHU.Sorting.DecisionTree`; the book's trees are the special case with no self-comparison.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 3.10, p. 101

import Mathlib
import Definitions.hex_db.hex_81.Def_AHU_Sorting_DecisionTree
import Definitions.hex_1f.hex_7a.Def_AHU_Sorting_Selects

namespace AHU.Sorting

/-- **Theorem 3.10** (Aho–Hopcroft–Ullman 1974, p. 101), corrected to reachable leaves. If `T` is a
decision tree that selects the `k`th smallest element in a set `S`, `‖S‖ = n`, then every leaf of
`T` that is reached by some input of `n` distinct elements has depth at least `n − 1`.

A leaf is given by its root-to-leaf path `p` (output `m`); its depth is `p.length`. -/
theorem theorem_3_10 {n : ℕ} (T : DecisionTree n (Fin n)) (k : ℕ) (hT : Selects T k)
    (p : List (Comparison n)) (m : Fin n) (hp : T.IsLeafPath p m) (hreach : T.Reachable p) :
    n - 1 ≤ p.length := by sorry

end AHU.Sorting
