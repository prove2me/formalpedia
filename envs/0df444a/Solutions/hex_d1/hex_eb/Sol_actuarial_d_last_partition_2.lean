-- Prove2me | solution 2 for actuarial_d_last_partition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:44.376339+00:00
-- url     : https://prove2.me/submissions/d49af9fc-5e16-4a93-bc80-753832c5e77c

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
theorem solution (i j t : ℕ) : last i j t = both i j t + onlyX i j t + onlyY i j t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
