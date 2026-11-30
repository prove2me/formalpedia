-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.gramRow2_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T14:24:46.51974+00:00
-- url     : https://prove2.me/submissions/24466fd5-6224-4646-bb75-6b6707bae000

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147
import Theorems.hex_eb.hex_93.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_0_e
import Theorems.hex_9b.hex_fe.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_1_e
import Theorems.hex_fc.hex_72.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_2_e
import Theorems.hex_a6.hex_e8.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_3_e
import Theorems.hex_32.hex_2f.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_4_e
import Theorems.hex_d4.hex_23.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_5_e
import Theorems.hex_49.hex_a9.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_6_e
import Theorems.hex_ec.hex_05.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_7_e
import Theorems.hex_c1.hex_dc.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_8_e
import Theorems.hex_0a.hex_ae.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_9_e
import Theorems.hex_31.hex_63.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_10_e
import Theorems.hex_7b.hex_48.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_11_e
import Theorems.hex_5e.hex_6e.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_12_e
import Theorems.hex_c4.hex_e9.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_13_e
import Theorems.hex_30.hex_49.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_14_e
import Theorems.hex_b0.hex_5c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_15_e
import Theorems.hex_e2.hex_b6.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_16_e
import Theorems.hex_62.hex_be.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_17_e
import Theorems.hex_ed.hex_f3.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_18_e
import Theorems.hex_e2.hex_32.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_19_e
import Theorems.hex_f5.hex_07.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_20_e
import Theorems.hex_05.hex_c6.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_21_e
import Theorems.hex_a3.hex_f3.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_22_e
import Theorems.hex_4d.hex_36.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_23_e
import Theorems.hex_df.hex_a8.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_24_e
import Theorems.hex_2e.hex_f9.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_25_e
import Theorems.hex_4b.hex_76.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_2_26_e

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem gramRow2_e_oai : ∀ j : Fin 27, Z 2 j =
    ∑ k, lowerUnit entries k 2 * D k * lowerUnit entries k j := by
  intro j
  fin_cases j
  · exact entry_2_0_e
  · exact entry_2_1_e
  · exact entry_2_2_e
  · exact entry_2_3_e
  · exact entry_2_4_e
  · exact entry_2_5_e
  · exact entry_2_6_e
  · exact entry_2_7_e
  · exact entry_2_8_e
  · exact entry_2_9_e
  · exact entry_2_10_e
  · exact entry_2_11_e
  · exact entry_2_12_e
  · exact entry_2_13_e
  · exact entry_2_14_e
  · exact entry_2_15_e
  · exact entry_2_16_e
  · exact entry_2_17_e
  · exact entry_2_18_e
  · exact entry_2_19_e
  · exact entry_2_20_e
  · exact entry_2_21_e
  · exact entry_2_22_e
  · exact entry_2_23_e
  · exact entry_2_24_e
  · exact entry_2_25_e
  · exact entry_2_26_e

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.gramRow2_e_oai := @OAI.MUB6.Certificate.GramData.Block3.gramRow2_e_oai
