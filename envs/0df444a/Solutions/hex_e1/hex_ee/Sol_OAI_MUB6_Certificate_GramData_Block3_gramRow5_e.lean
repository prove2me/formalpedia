-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.gramRow5_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T14:24:34.915794+00:00
-- url     : https://prove2.me/submissions/cdacdcea-d9ed-482d-b0fc-67ccaeb1913b

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147
import Theorems.hex_82.hex_51.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_0_e
import Theorems.hex_3b.hex_11.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_1_e
import Theorems.hex_fc.hex_b1.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_2_e
import Theorems.hex_55.hex_9e.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_3_e
import Theorems.hex_ef.hex_88.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_4_e
import Theorems.hex_5c.hex_3e.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_5_e
import Theorems.hex_c3.hex_d1.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_6_e
import Theorems.hex_e3.hex_bd.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_7_e
import Theorems.hex_c0.hex_b8.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_8_e
import Theorems.hex_9f.hex_05.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_9_e
import Theorems.hex_9a.hex_9d.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_10_e
import Theorems.hex_28.hex_61.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_11_e
import Theorems.hex_fc.hex_52.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_12_e
import Theorems.hex_d3.hex_4c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_13_e
import Theorems.hex_cd.hex_ea.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_14_e
import Theorems.hex_78.hex_24.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_15_e
import Theorems.hex_2a.hex_af.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_16_e
import Theorems.hex_bc.hex_b6.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_17_e
import Theorems.hex_70.hex_d7.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_18_e
import Theorems.hex_12.hex_92.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_19_e
import Theorems.hex_73.hex_a2.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_20_e
import Theorems.hex_96.hex_e7.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_21_e
import Theorems.hex_18.hex_77.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_22_e
import Theorems.hex_3e.hex_fa.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_23_e
import Theorems.hex_80.hex_c1.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_24_e
import Theorems.hex_10.hex_c8.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_25_e
import Theorems.hex_34.hex_7d.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_5_26_e

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem gramRow5_e_oai : ∀ j : Fin 27, Z 5 j =
    ∑ k, lowerUnit entries k 5 * D k * lowerUnit entries k j := by
  intro j
  fin_cases j
  · exact entry_5_0_e
  · exact entry_5_1_e
  · exact entry_5_2_e
  · exact entry_5_3_e
  · exact entry_5_4_e
  · exact entry_5_5_e
  · exact entry_5_6_e
  · exact entry_5_7_e
  · exact entry_5_8_e
  · exact entry_5_9_e
  · exact entry_5_10_e
  · exact entry_5_11_e
  · exact entry_5_12_e
  · exact entry_5_13_e
  · exact entry_5_14_e
  · exact entry_5_15_e
  · exact entry_5_16_e
  · exact entry_5_17_e
  · exact entry_5_18_e
  · exact entry_5_19_e
  · exact entry_5_20_e
  · exact entry_5_21_e
  · exact entry_5_22_e
  · exact entry_5_23_e
  · exact entry_5_24_e
  · exact entry_5_25_e
  · exact entry_5_26_e

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.gramRow5_e_oai := @OAI.MUB6.Certificate.GramData.Block3.gramRow5_e_oai
