-- Prove2me | Theorems.hex_1b.hex_e1.Thm_TarskiQuasiFPT_UpperBound_Recursion_base_one
-- name    : TarskiQuasiFPT.UpperBound.Recursion.base_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:08:31.237852+00:00
-- url     : https://prove2.me/theorems/1be1259c-aa1d-5569-9f35-1eace0753c6e
-- title:
--   Tarski$^*(n,1)$ by binary search
-- statement:
--   For every $n\ge1$ there is a deterministic decision tree that finds a solution of every monotone labelled function $g:[n]\to[n]\times\{\pm1\}$, i.e. a point $x$ with ($x\le g(x)_1$ and label $+1$) or ($g(x)_1\le x$ and label $-1$), within
--
--   $$\lfloor\log_2 n\rfloor+1$$
--
--   queries. This is the base case $\mathrm{SafeTarski}^*(n,1)=O(\log n)$ used in the proof of Theorem 5 and in Appendix A.
-- source:
--   Chen–Gao–Li–Rubinstein–Yannakakis, STOC 2027 submission #403, proof of Theorem 5 (p. 13: SafeTarski*(n,1) = O(log n))

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_e3.hex_d6.Def_TarskiQuasiFPT_UpperBound_Grid
import Definitions.hex_ae.hex_3f.Def_TarskiQuasiFPT_UpperBound_QueryComplexity
import Definitions.hex_8a.hex_5e.Def_TarskiQuasiFPT_UpperBound_QueryAnswerSets

set_option autoImplicit false

open QAlgorithms

namespace TarskiQuasiFPT.UpperBound

/-- one-dimensional binary search for `Tarski*(n, 1)` -/
theorem Recursion.base_one {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : DecisionTree (Point n 1) (Point n 1 × Label) (Point n 1),
      ∀ g : Point n 1 → Point n 1 × Label, Monotone g →
        IsSolution g (U.eval g) ∧ U.queries g ≤ Nat.log 2 n + 1 := by sorry

end TarskiQuasiFPT.UpperBound
