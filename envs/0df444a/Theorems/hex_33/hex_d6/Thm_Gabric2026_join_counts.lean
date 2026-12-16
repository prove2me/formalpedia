-- Prove2me | Theorems.hex_33.hex_d6.Thm_Gabric2026_join_counts
-- name    : Gabric2026.join_counts
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:34:54.655106+00:00
-- url     : https://prove2.me/theorems/33d6d8a3-4011-514b-a6e5-e237ae46dc38
-- title:
--   Section 3.2: letter counts under the join
-- statement:
--   |J(x,y)|_0 = |x| + |y|_0, |J(x,y)|_1 = |x|_1 + |y| and |L(x)| = |x| + |x|_1.
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Proof of Lemma 5

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem join_counts (x y : List (Fin 2)) :
    (join x y).count 0 = x.length + y.count 0 ∧ (join x y).count 1 = x.count 1 + y.length ∧
    (subL x).length = x.length + x.count 1 := by
  sorry

end Gabric2026
