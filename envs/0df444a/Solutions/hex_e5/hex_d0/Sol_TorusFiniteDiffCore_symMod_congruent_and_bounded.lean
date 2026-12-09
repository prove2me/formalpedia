-- Prove2me | solution 1 for TorusFiniteDiffCore.symMod_congruent_and_bounded
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:37:08.715496+00:00
-- url     : https://prove2.me/submissions/6f1c4fc1-359b-4ac9-a22a-9585f7f6ffbb

import Definitions.hex_0e.hex_5f.Def_TorusFiniteDiffCore_8YK9DC

open TorusFiniteDiffCore

theorem solution (a m : Int) (hm : 1 ≤ m) :
    (∃ q : Int, a - symMod a m = m * q) ∧
    (-m < 2 * symMod a m ∧ 2 * symMod a m ≤ m) := by
  have hm_pos : 0 < m := by omega
  have hmod_ge : 0 ≤ a % m := Int.emod_nonneg a (by omega)
  have hmod_lt : a % m < m := Int.emod_lt_of_pos a hm_pos
  have hdiv : m * (a / m) + a % m = a := Int.mul_ediv_add_emod a m
  unfold symMod
  dsimp only
  split
  · rename_i hgt
    refine ⟨⟨a / m + 1, ?_⟩, ?_⟩
    · rw [Int.mul_add, Int.mul_one]; omega
    · omega
  · rename_i hle
    refine ⟨⟨a / m, ?_⟩, ?_⟩
    · omega
    · omega
