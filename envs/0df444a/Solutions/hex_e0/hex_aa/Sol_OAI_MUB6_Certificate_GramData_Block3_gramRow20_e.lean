-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.gramRow20_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T14:24:45.758185+00:00
-- url     : https://prove2.me/submissions/bd8121c7-fa68-4c73-8e06-299a5d516d03

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147
import Theorems.hex_23.hex_e3.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_0_e
import Theorems.hex_ed.hex_76.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_1_e
import Theorems.hex_99.hex_d4.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_2_e
import Theorems.hex_6a.hex_e2.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_3_e
import Theorems.hex_4e.hex_25.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_4_e
import Theorems.hex_bd.hex_79.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_5_e
import Theorems.hex_af.hex_b0.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_6_e
import Theorems.hex_01.hex_51.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_7_e
import Theorems.hex_2a.hex_6f.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_8_e
import Theorems.hex_5c.hex_dd.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_9_e
import Theorems.hex_73.hex_33.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_10_e
import Theorems.hex_94.hex_35.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_11_e
import Theorems.hex_41.hex_b3.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_12_e
import Theorems.hex_48.hex_71.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_13_e
import Theorems.hex_6b.hex_b0.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_14_e
import Theorems.hex_47.hex_c1.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_15_e
import Theorems.hex_a6.hex_6b.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_16_e
import Theorems.hex_66.hex_52.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_17_e
import Theorems.hex_5c.hex_e1.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_18_e
import Theorems.hex_8f.hex_a8.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_19_e
import Theorems.hex_6b.hex_0b.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_20_e
import Theorems.hex_ae.hex_ef.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_21_e
import Theorems.hex_fa.hex_da.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_22_e
import Theorems.hex_9d.hex_c7.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_23_e
import Theorems.hex_3c.hex_e0.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_24_e
import Theorems.hex_fe.hex_ce.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_25_e
import Theorems.hex_8b.hex_de.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_20_26_e

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem gramRow20_e_oai : ∀ j : Fin 27, Z 20 j =
    ∑ k, lowerUnit entries k 20 * D k * lowerUnit entries k j := by
  intro j
  fin_cases j
  · exact entry_20_0_e
  · exact entry_20_1_e
  · exact entry_20_2_e
  · exact entry_20_3_e
  · exact entry_20_4_e
  · exact entry_20_5_e
  · exact entry_20_6_e
  · exact entry_20_7_e
  · exact entry_20_8_e
  · exact entry_20_9_e
  · exact entry_20_10_e
  · exact entry_20_11_e
  · exact entry_20_12_e
  · exact entry_20_13_e
  · exact entry_20_14_e
  · exact entry_20_15_e
  · exact entry_20_16_e
  · exact entry_20_17_e
  · exact entry_20_18_e
  · exact entry_20_19_e
  · exact entry_20_20_e
  · exact entry_20_21_e
  · exact entry_20_22_e
  · exact entry_20_23_e
  · exact entry_20_24_e
  · exact entry_20_25_e
  · exact entry_20_26_e

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.gramRow20_e_oai := @OAI.MUB6.Certificate.GramData.Block3.gramRow20_e_oai
