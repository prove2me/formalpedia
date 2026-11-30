-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.gramRow23_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T14:24:21.487315+00:00
-- url     : https://prove2.me/submissions/4377f40d-4592-42fe-8781-17eaf89a9a28

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147
import Theorems.hex_61.hex_fe.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_0_e
import Theorems.hex_a4.hex_88.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_1_e
import Theorems.hex_0b.hex_a5.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_2_e
import Theorems.hex_45.hex_37.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_3_e
import Theorems.hex_bc.hex_54.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_4_e
import Theorems.hex_5e.hex_5c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_5_e
import Theorems.hex_45.hex_7a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_6_e
import Theorems.hex_18.hex_5f.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_7_e
import Theorems.hex_59.hex_21.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_8_e
import Theorems.hex_63.hex_8d.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_9_e
import Theorems.hex_e8.hex_c9.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_10_e
import Theorems.hex_93.hex_b6.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_11_e
import Theorems.hex_d3.hex_b2.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_12_e
import Theorems.hex_a6.hex_6c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_13_e
import Theorems.hex_f3.hex_11.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_14_e
import Theorems.hex_c5.hex_4c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_15_e
import Theorems.hex_6e.hex_9f.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_16_e
import Theorems.hex_4f.hex_9f.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_17_e
import Theorems.hex_4b.hex_84.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_18_e
import Theorems.hex_a8.hex_b0.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_19_e
import Theorems.hex_a4.hex_75.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_20_e
import Theorems.hex_92.hex_20.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_21_e
import Theorems.hex_69.hex_a8.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_22_e
import Theorems.hex_73.hex_33.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_23_e
import Theorems.hex_85.hex_91.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_24_e
import Theorems.hex_18.hex_44.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_25_e
import Theorems.hex_01.hex_06.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_23_26_e

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem gramRow23_e_oai : ∀ j : Fin 27, Z 23 j =
    ∑ k, lowerUnit entries k 23 * D k * lowerUnit entries k j := by
  intro j
  fin_cases j
  · exact entry_23_0_e
  · exact entry_23_1_e
  · exact entry_23_2_e
  · exact entry_23_3_e
  · exact entry_23_4_e
  · exact entry_23_5_e
  · exact entry_23_6_e
  · exact entry_23_7_e
  · exact entry_23_8_e
  · exact entry_23_9_e
  · exact entry_23_10_e
  · exact entry_23_11_e
  · exact entry_23_12_e
  · exact entry_23_13_e
  · exact entry_23_14_e
  · exact entry_23_15_e
  · exact entry_23_16_e
  · exact entry_23_17_e
  · exact entry_23_18_e
  · exact entry_23_19_e
  · exact entry_23_20_e
  · exact entry_23_21_e
  · exact entry_23_22_e
  · exact entry_23_23_e
  · exact entry_23_24_e
  · exact entry_23_25_e
  · exact entry_23_26_e

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.gramRow23_e_oai := @OAI.MUB6.Certificate.GramData.Block3.gramRow23_e_oai
