-- Prove2me | Theorems.hex_3d.hex_0e.Thm_TarskiQuasiFPT_UpperBound_Recursion_lemma_9_tree
-- name    : TarskiQuasiFPT.UpperBound.Recursion.lemma_9_tree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:08:31.523692+00:00
-- url     : https://prove2.me/theorems/3d0ec05d-7c06-5edc-aa08-b82b267cba17
-- title:
--   Lemma 9 (tree form): coordinate separation costs one SafeTarski$^*(n,k-1)$ call plus one query
-- statement:
--   Let $Q$ be a safe query-answer set over $[n]^k$ such that $(\mathrm{Fix}^-(Q),\mathrm{Fix}^+(Q))$ is coordinate-separable along the last coordinate $c$ (the paper's coordinate $k$), and let $B\in\mathbb N$. Suppose some deterministic decision tree finds a solution of every safe labelled function on $[n]^{k-1}$ within $B$ queries. Then there is a deterministic decision tree that, against every safe $g$ consistent with $Q$, outputs a solution of $g$ after at most $B+1$ queries.
--
--   This is Lemma 9 of the source with $\mathrm{SafeTarski}^*(n,k-1)$ replaced by the query bound $B$ of a given tree.
-- source:
--   Chen–Gao–Li–Rubinstein–Yannakakis, STOC 2027 submission #403, Lemma 9 (p. 8)

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_e3.hex_d6.Def_TarskiQuasiFPT_UpperBound_Grid
import Definitions.hex_ae.hex_3f.Def_TarskiQuasiFPT_UpperBound_QueryComplexity
import Definitions.hex_8a.hex_5e.Def_TarskiQuasiFPT_UpperBound_QueryAnswerSets

set_option autoImplicit false

open QAlgorithms

namespace TarskiQuasiFPT.UpperBound

/-- Lemma 9, tree form. -/
theorem Recursion.lemma_9_tree {n k : ℕ} [NeZero n] (c : Fin k) (hc : (c : ℕ) + 1 = k)
    (Q : QASet n k) (hQ : IsSafeQA Q)
    (hsep : CoordSeparable c (FixMinus Q) (FixPlus Q)) (B : ℕ)
    (hB : ∃ U : DecisionTree (Point n (k - 1)) (Point n (k - 1) × Label) (Point n (k - 1)),
      ∀ g : Point n (k - 1) → Point n (k - 1) × Label, IsSafe g →
        IsSolution g (U.eval g) ∧ U.queries g ≤ B) :
    ∃ T : DecisionTree (Point n k) (Point n k × Label) (Point n k),
      ∀ g : Point n k → Point n k × Label, IsSafe g → Consistent g Q →
        IsSolution g (T.eval g) ∧ T.queries g ≤ B + 1 := by sorry

end TarskiQuasiFPT.UpperBound
