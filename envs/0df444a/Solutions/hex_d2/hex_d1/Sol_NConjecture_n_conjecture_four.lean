-- Prove2me | solution 1 for NConjecture.n_conjecture_four
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-14T16:53:56.06169+00:00
-- url     : https://prove2.me/submissions/41f44303-a448-416f-828a-12a870bd85c4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_2b.hex_1f.Def_NConjecture_Defs
import Theorems.hex_ad.hex_a4.Thm_NConjecture_n_conjecture

open scoped BigOperators

/-!
`NConjecture.n_conjecture_four` is the `n = 4` instance of the general Browkin–Brzeziński
`n`-conjecture, which is stated for all `n ≥ 3`.  This records the instantiation so that the
graph reads `n-conjecture ⟹ n = 4 ⟹ abc`.
-/

theorem solution : NConjecture.conjAt 4 := NConjecture.n_conjecture 4 (by norm_num)
