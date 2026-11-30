-- Prove2me | solution 1 for actuarial_e_spouse_deferred_after_settlement
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T20:31:21.701219+00:00
-- url     : https://prove2.me/submissions/276f3b12-cde8-42f0-9244-519b6ebcf518

import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_c0.hex_3d.Def_actuarial_e_spouseDue

open ActuarialDeathE



theorem solution (i j : ℕ) : spouseDue i j (i + 1) = 0 := by
  unfold spouseDue
  rw [if_neg (by omega)]

