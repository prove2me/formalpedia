-- Prove2me | solution 1 for actuarial_d_last_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-10-13T09:50:53.53005+00:00
-- url     : https://prove2.me/submissions/d2450af7-454c-47bd-90a1-f18fe4477cba

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_3e.hex_32.Def_actuarial_d_dead
import Definitions.hex_5b.hex_cd.Def_actuarial_d_both
import Definitions.hex_03.hex_8b.Def_actuarial_d_onlyX
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_1f.hex_f5.Def_actuarial_d_neither
import Definitions.hex_ad.hex_02.Def_actuarial_d_last

open ActuarialJointD

theorem solution (i j t : ℕ) : last i j t = alive i t + alive j t - both i j t := by
  simp only [last, onlyY, dead, alive, onlyX, both, neither]
  grind
