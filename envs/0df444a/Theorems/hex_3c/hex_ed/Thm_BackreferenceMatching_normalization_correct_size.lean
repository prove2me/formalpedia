-- Prove2me | Theorems.hex_3c.hex_ed.Thm_BackreferenceMatching_normalization_correct_size
-- name    : BackreferenceMatching.normalization_correct_size
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-01T16:41:45.6475+00:00
-- url     : https://prove2.me/theorems/3ceddfae-ef39-5a3f-b5a1-afb5433eb0c9
-- title:
--   Correctness and output size of one-use normalization
-- statement:
--   The explicit normalizer preserves the language of every one-use expression $E$. For $m=|E|$, the number of branches and the sizes of the fallback expression, $A_i$, and $C_i$ are at most $5m^2$. The sizes of $B_i$ and $D_i$ are at most $5m$. The full serialized output has at most $23m^4$ entries. The size bounds also hold on expressions outside the one-use class.
-- source:
--   Soh Kumabe and Yuya Uezato, On the Complexity of the Matching Problem of Regular Expressions with Backreferences, Theorem 6 and Appendix B. https://arxiv.org/html/2605.07289v1#A2

import Definitions.hex_81.hex_67.Def_BackreferenceMatching_OneUseNormalizer
import Definitions.hex_a3.hex_a8.Def_BackreferenceMatching_Algorithms

namespace BackreferenceMatching

theorem normalization_correct_size (q : ℕ) (e : Expr q) :
    NormalSize 5 e.size (normalize e) ∧ (normalize e).code.length ≤ 23*e.size^4 ∧
    (BoundedUse 1 e → ∀ w, Matches e w ↔ (normalize e).accepts w) := by sorry

end BackreferenceMatching
