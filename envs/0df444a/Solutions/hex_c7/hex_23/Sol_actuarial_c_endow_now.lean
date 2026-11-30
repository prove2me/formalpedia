-- Prove2me | solution 1 for actuarial_c_endow_now
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-10-13T09:42:34.310069+00:00
-- url     : https://prove2.me/submissions/d47c1cc4-7a08-4833-aad7-a90ddf1183d1

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_cf.hex_73.Def_actuarial_c_alive
import Definitions.hex_01.hex_6d.Def_actuarial_c_death
import Definitions.hex_4b.hex_52.Def_actuarial_c_total
import Definitions.hex_e3.hex_93.Def_actuarial_c_termPath
import Definitions.hex_c5.hex_a5.Def_actuarial_c_purePath
import Definitions.hex_86.hex_98.Def_actuarial_c_endowPath
import Definitions.hex_08.hex_ae.Def_actuarial_c_endow

open ActuarialAssurances

theorem solution (h : ℕ) (v : ℝ) (b p : ℕ → ℝ) : endow h 0 v b p=total h p := by
  simp [endow, endowPath, purePath, alive, termPath, death, total]
