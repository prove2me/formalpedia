-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise421.upSet_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:33:42.10713+00:00
-- url     : https://prove2.me/submissions/681407cc-fa09-4a6e-a209-f484deb17152

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421
import Theorems.hex_34.hex_9c.Thm_Scott1980_Neighborhood_Exercise421_upSet_zero
import Theorems.hex_c4.hex_e2.Thm_Scott1980_Neighborhood_Exercise421_upSet_succ

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414
namespace Scott1980.Neighborhood.Exercise421
theorem _root_.solution (s : ℕ → Set ℕ) (h0 : s 0 = Set.univ)
    (hsucc : ∀ m, s (m + 1) = succImage (s m)) : s = upSet := by
  funext m
  induction m with
  | zero => rw [h0, upSet_zero]
  | succ k ih => rw [hsucc k, ih, upSet_succ]
end Scott1980.Neighborhood.Exercise421
