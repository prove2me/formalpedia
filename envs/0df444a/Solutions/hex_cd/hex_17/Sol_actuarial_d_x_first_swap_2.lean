-- Prove2me | solution 2 for actuarial_d_x_first_swap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:46.340252+00:00
-- url     : https://prove2.me/submissions/db14cd43-6b75-4b4b-9bcc-f59fd0d6b65e

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_f4.hex_bf.Def_actuarial_d_firstPath
import Definitions.hex_4b.hex_e9.Def_actuarial_d_secondPath
import Definitions.hex_ed.hex_34.Def_actuarial_d_xFirstPath
import Definitions.hex_db.hex_9b.Def_actuarial_d_yFirstPath
import Definitions.hex_e1.hex_e9.Def_actuarial_d_xSecondPath
import Definitions.hex_21.hex_5d.Def_actuarial_d_ySecondPath
import Definitions.hex_34.hex_a5.Def_actuarial_d_tiePath

open ActuarialJointD
theorem solution (h i j : ℕ) (d : ℕ → ℝ) : xFirstPath h d i j = yFirstPath h d j i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
