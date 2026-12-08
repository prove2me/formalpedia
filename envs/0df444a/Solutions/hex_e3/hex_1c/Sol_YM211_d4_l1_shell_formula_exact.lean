-- Prove2me | solution 1 for YM211.d4_l1_shell_formula_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T06:26:54.051947+00:00
-- url     : https://prove2.me/submissions/9303ad23-d630-45e1-8dab-695f5626af08

import Definitions.hex_13.hex_3d.Def_Core_95B96Y

open YM211

theorem solution :
    d4L1Shell 1 = 32 ∧
    d4L1Shell 2 = 192 ∧
    d4L1Shell 3 = 608 ∧
    d4L1Shell 4 = 1408 ∧
    d4L1Shell 5 = 2720 ∧
    d4L1Shell 6 = 4672 ∧
    (∀ r : Mod3, (mod3Val r * (2 * mod3Val r * mod3Val r + 1)) % 3 = 0) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r
  cases r <;> rfl
