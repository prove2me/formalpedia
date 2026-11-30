-- Prove2me | Theorems.hex_3f.hex_2a.Thm_TarskiQuasiFPT_UpperBound_Recursion_theorem_5_tree
-- name    : TarskiQuasiFPT.UpperBound.Recursion.theorem_5_tree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:08:31.81847+00:00
-- url     : https://prove2.me/theorems/3f2a51c7-3923-5e7c-a6cc-45b236d4af4d
-- title:
--   Theorem 5 (tree form): the SafeTarski$^*$ recursion with an explicit round count
-- statement:
--   Let $n\ge1$, $k\ge2$ and $B_1,B_2\in\mathbb N$. Suppose some deterministic decision tree finds a solution of every safe labelled function on $[n]^{k-1}$ within $B_1$ queries, and, when $\lfloor k/2\rfloor-1\ge1$, some deterministic decision tree finds a solution of every safe labelled function on $[n]^{\lfloor k/2\rfloor-1}$ within $B_2$ queries. Then some deterministic decision tree finds a solution of every safe labelled function $g:[n]^k\to[n]^k\times\{\pm1\}$ within
--
--   $$B_1+1+2^k\cdot 2k\,(\lfloor\log_2 n\rfloor+1)\cdot(B_2+1)$$
--
--   queries.
--
--   This is the recurrence of §2.8: at most $2^k\cdot2k(\lfloor\log_2n\rfloor+1)$ rounds of Lemmas 10 and 12 remove all bad point-pairs, after which Lemma 9 finishes. It gives $\mathrm{SafeTarski}^*(n,k)=O(k2^k\log n\cdot\mathrm{SafeTarski}^*(n,\lfloor k/2\rfloor-1))$ once unrolled.
-- source:
--   Chen–Gao–Li–Rubinstein–Yannakakis, STOC 2027 submission #403, Theorem 5 and its proof in §2.8 (pp. 4, 13)

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_e3.hex_d6.Def_TarskiQuasiFPT_UpperBound_Grid
import Definitions.hex_ae.hex_3f.Def_TarskiQuasiFPT_UpperBound_QueryComplexity
import Definitions.hex_8a.hex_5e.Def_TarskiQuasiFPT_UpperBound_QueryAnswerSets

set_option autoImplicit false

open QAlgorithms

namespace TarskiQuasiFPT.UpperBound

/-- Theorem 5, tree form (explicit number of rounds). -/
theorem Recursion.theorem_5_tree {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (B1 B2 : ℕ)
    (h1 : ∃ U : DecisionTree (Point n (k - 1)) (Point n (k - 1) × Label) (Point n (k - 1)),
      ∀ g : Point n (k - 1) → Point n (k - 1) × Label, IsSafe g →
        IsSolution g (U.eval g) ∧ U.queries g ≤ B1)
    (h2 : 1 ≤ k / 2 - 1 →
      ∃ U : DecisionTree (Point n (k / 2 - 1)) (Point n (k / 2 - 1) × Label) (Point n (k / 2 - 1)),
        ∀ g : Point n (k / 2 - 1) → Point n (k / 2 - 1) × Label, IsSafe g →
          IsSolution g (U.eval g) ∧ U.queries g ≤ B2) :
    ∃ T : DecisionTree (Point n k) (Point n k × Label) (Point n k),
      ∀ g : Point n k → Point n k × Label, IsSafe g →
        IsSolution g (T.eval g) ∧
        T.queries g ≤ B1 + 1 + 2 ^ k * (2 * k * (Nat.log 2 n + 1)) * (B2 + 1) := by sorry

end TarskiQuasiFPT.UpperBound
