-- Prove2me | Theorems.hex_22.hex_eb.Thm_WalkingCat_q54_minimal_z_right
-- name    : WalkingCat.q54_minimal_z_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T06:24:05.525749+00:00
-- url     : https://prove2.me/theorems/22eb8269-5f8b-512e-8704-ccc905112857
-- title:
--   Q54 minimum Z-logical support, right block origin
-- statement:
--   In the Q54 bivariate-bicycle code, a minimum-weight nontrivial Z-logical operator with a nonzero coordinate at the origin of the right block has weight at least ten. The two block origins represent all possible nonzero support locations under translation.
-- source:
--   https://arxiv.org/html/2604.19481v1, Table XXX, exact distance of Q54

import Mathlib
import Definitions.hex_85.hex_b1.Def_BBCode_Setting
import Definitions.hex_00.hex_07.Def_WalkingCat_Codes

theorem WalkingCat.q54_minimal_z_right
    (v : BBCode.Qubit 27 1 → ZMod 2)
    (hlog : BBCode.IsZLogical WalkingCat.q54A WalkingCat.q54B v)
    (hanchor : v (Sum.inr 0) ≠ 0)
    (hmin : ∀ w : BBCode.Qubit 27 1 → ZMod 2,
      BBCode.weight w < BBCode.weight v → ¬ BBCode.IsZLogical WalkingCat.q54A WalkingCat.q54B w) :
    10 ≤ BBCode.weight v := by sorry
