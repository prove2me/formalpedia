-- Prove2me | Theorems.hex_23.hex_50.Thm_AHU_Sorting_lemma_3_3
-- name    : AHU.Sorting.lemma_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:58:18.458275+00:00
-- url     : https://prove2.me/theorems/23509301-b1aa-5850-9f2a-0514a86b334e
-- title:
--   Lemma 3.3 — if path p determines that a_m is the k-th smallest, every other a_i is R_p⁺-related to a_m
-- statement:
--   Let $p$ be a path of a decision tree on $n$ elements $a_1,\dots,a_n$ starting at the root (ending at a leaf or at an interior vertex). If path $p$ determines that element $a_m$ is the $k$th smallest in $S$, then for each $i\ne m$, $1\le i\le n$, either $a_i\,R_p^+\,a_m$ or $a_m\,R_p^+\,a_i$.
--
--   Differences from the source:
--   - reading: "path $p$ determines that $a_m$ is the $k$th smallest" (undefined in the book) → some input of distinct elements follows $p$, and on every input of distinct elements that follows $p$, $a_m$ is the $k$th smallest; reason: the proof (p. 100) constructs linear orders consistent with $R_p^+$ that follow $p$, which needs $p$ to be followed by some input; without it an inconsistent path (e.g. $n=3$, $p$ records $a_1<a_2$ then $a_2<a_1$) "determines" anything vacuously while $a_3$ is unrelated to $a_1$ (DISPROOF.md).
--   - encoding: indices $1,\dots,n$ → `Fin n` (0-based); a path from the root is the list of its comparisons and outcomes (a prefix of a root-to-leaf path); reason: Lean convention; same instances.
--   - generalization: the trees of §3.7, in which no element is compared to itself (p. 100) → decision trees that may also compare an element with itself (such a comparison always branches right and adds nothing to $R_p$); reason: Lean convention of `AHU.Sorting.DecisionTree`; the book's trees are the special case with no self-comparison.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 3.3, p. 100

import Mathlib
import Definitions.hex_db.hex_81.Def_AHU_Sorting_DecisionTree
import Definitions.hex_1f.hex_7a.Def_AHU_Sorting_Selects
import Definitions.hex_e1.hex_71.Def_AHU_Sorting_Rp

namespace AHU.Sorting

/-- **Lemma 3.3** (Aho–Hopcroft–Ullman 1974, p. 100). Let `p` be a path of a decision tree `T` on
`n` elements starting at the root (it ends at a leaf or at an interior vertex: `p` followed by some
`q` is a root-to-leaf path). If path `p` determines that element `a_m` is the `k`th smallest in
`S`, then for each `i ≠ m`, either `a_i R_p⁺ a_m` or `a_m R_p⁺ a_i`. -/
theorem lemma_3_3 {n : ℕ} {β : Type} (T : DecisionTree n β) (p : List (Comparison n))
    (hp : ∃ (q : List (Comparison n)) (out : β), T.IsLeafPath (p ++ q) out)
    (m : Fin n) (k : ℕ) (hdet : PathDetermines p m k) :
    ∀ i : Fin n, i ≠ m → RpPlus p i m ∨ RpPlus p m i := by sorry

end AHU.Sorting
