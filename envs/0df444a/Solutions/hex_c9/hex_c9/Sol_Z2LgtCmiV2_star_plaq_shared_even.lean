-- Prove2me | solution 1 for Z2LgtCmiV2.star_plaq_shared_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:09:40.264476+00:00
-- url     : https://prove2.me/submissions/395139da-228d-43d8-9c51-a222dbaf3ebc

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH
import Theorems.hex_d7.hex_82.Thm_Z2LgtCmiV2_star_plaq_shared_zero_or_two

open Z2LgtCmiV2

theorem solution (vx vy px py : Nat) :
    starPlaqShared vx vy px py % 2 = 0 := by
  cases star_plaq_shared_zero_or_two vx vy px py with
  | inl h => simp [h]
  | inr h => simp [h]
