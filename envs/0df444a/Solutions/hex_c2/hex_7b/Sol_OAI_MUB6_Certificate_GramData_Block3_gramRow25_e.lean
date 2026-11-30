-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.gramRow25_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T14:24:39.458493+00:00
-- url     : https://prove2.me/submissions/e552a3cb-6a22-4f58-a3d2-e59e125d1ae9

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147
import Theorems.hex_30.hex_ba.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_0_e
import Theorems.hex_6b.hex_7e.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_1_e
import Theorems.hex_62.hex_3c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_2_e
import Theorems.hex_f9.hex_8a.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_3_e
import Theorems.hex_66.hex_2b.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_4_e
import Theorems.hex_ae.hex_c1.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_5_e
import Theorems.hex_89.hex_03.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_6_e
import Theorems.hex_90.hex_e6.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_7_e
import Theorems.hex_54.hex_86.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_8_e
import Theorems.hex_81.hex_e9.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_9_e
import Theorems.hex_7d.hex_29.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_10_e
import Theorems.hex_ed.hex_f8.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_11_e
import Theorems.hex_ff.hex_00.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_12_e
import Theorems.hex_4f.hex_15.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_13_e
import Theorems.hex_a6.hex_9d.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_14_e
import Theorems.hex_39.hex_4c.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_15_e
import Theorems.hex_b8.hex_92.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_16_e
import Theorems.hex_0d.hex_fd.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_17_e
import Theorems.hex_7b.hex_df.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_18_e
import Theorems.hex_43.hex_3d.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_19_e
import Theorems.hex_89.hex_cc.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_20_e
import Theorems.hex_91.hex_e7.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_21_e
import Theorems.hex_07.hex_fa.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_22_e
import Theorems.hex_02.hex_54.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_23_e
import Theorems.hex_ab.hex_46.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_24_e
import Theorems.hex_e6.hex_4d.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_25_e
import Theorems.hex_56.hex_9d.Thm_OAI_MUB6_Certificate_GramData_Block3_entry_25_26_e

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem gramRow25_e_oai : ∀ j : Fin 27, Z 25 j =
    ∑ k, lowerUnit entries k 25 * D k * lowerUnit entries k j := by
  intro j
  fin_cases j
  · exact entry_25_0_e
  · exact entry_25_1_e
  · exact entry_25_2_e
  · exact entry_25_3_e
  · exact entry_25_4_e
  · exact entry_25_5_e
  · exact entry_25_6_e
  · exact entry_25_7_e
  · exact entry_25_8_e
  · exact entry_25_9_e
  · exact entry_25_10_e
  · exact entry_25_11_e
  · exact entry_25_12_e
  · exact entry_25_13_e
  · exact entry_25_14_e
  · exact entry_25_15_e
  · exact entry_25_16_e
  · exact entry_25_17_e
  · exact entry_25_18_e
  · exact entry_25_19_e
  · exact entry_25_20_e
  · exact entry_25_21_e
  · exact entry_25_22_e
  · exact entry_25_23_e
  · exact entry_25_24_e
  · exact entry_25_25_e
  · exact entry_25_26_e

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.gramRow25_e_oai := @OAI.MUB6.Certificate.GramData.Block3.gramRow25_e_oai
