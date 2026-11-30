-- Prove2me | solution 1 for OAI.SharpPlanar.D_3_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-05T20:23:38.095466+00:00
-- url     : https://prove2.me/submissions/7b614897-0dc7-40f2-8ae6-84914f84d562

import Mathlib
import Definitions.hex_3c.hex_1c.Def_OAIQ098E018
import Theorems.hex_22.hex_0e.Thm_OAI_SharpPlanar_D_as_table_e
import Theorems.hex_04.hex_e7.Thm_OAI_SharpPlanar_b_pos_e
import Theorems.hex_2f.hex_32.Thm_OAI_SharpPlanar_b_sq_e

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Nodes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar

lemma b_lt_one : b < 1 := by nlinarith [b_sq_e, b_pos_e]

lemma one_sub_b_ne : 1 - b ≠ 0 := by linarith [b_lt_one]
lemma one_add_b_ne : 1 + b ≠ 0 := by linarith [b_pos_e]

lemma D_3_e_oai : D 3 = -Real.pi * (3+2*b) / 18 := by
  rw [D_as_table_e, show 3 % 12 = 3 from rfl,
    show residues.erase 3 = {0, 1, 4, 7, 9} from by decide]
  norm_num [sinTable, cosTable]
  ring_nf
  try simp only [b_sq_e]
  norm_num
  field_simp [one_sub_b_ne, one_add_b_ne]
  ring_nf
  simp only [b_sq_e]
  ring

end SharpPlanar

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.D_3_e_oai := @OAI.SharpPlanar.D_3_e_oai
