-- Prove2me | solution 1 for LL_CritZeroGrid1201.thirteen_grid_lower
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-03T00:42:16.261275+00:00
-- url     : https://prove2.me/submissions/aa1c857f-0826-49ef-88fc-bcfe17aa6e0a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_0c.hex_cb.Thm_LL_CritZeroGrid1201_em64_error
import Theorems.hex_f6.hex_fd.Thm_LL_CritZeroGrid1201_em64_grid_lower

open LL_CritZeroGrid1201

variable {q : ℕ} [NeZero q] in
theorem solution (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 13)
    (k : ℕ) (hk : k < 92) :
    1 / 100 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩‖ := by
  subst q
  let s : ℂ := ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩
  have hkr : (k : ℝ) ≤ 91 := by exact_mod_cast (show k ≤ 91 by omega)
  have hs : |s.im| ≤ 7 / 8 := by
    change |(2 * (k : ℝ) + 1) * (19 / 4000)| ≤ 7 / 8
    rw [abs_of_nonneg (by positivity)]
    linarith
  have err := em64_error χ s rfl hs
  have lo : 11 / 1000 ≤ ‖gridEM χ s‖ := em64_grid_lower χ hχ k hk
  have tri := norm_sub_le (DirichletCharacter.LFunction χ s)
    (DirichletCharacter.LFunction χ s - gridEM χ s)
  rw [sub_sub_cancel] at tri
  change 1 / 100 ≤ ‖DirichletCharacter.LFunction χ s‖
  linarith
