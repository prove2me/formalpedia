-- Prove2me | Theorems.hex_06.hex_a1.Thm_CrystallineSemistableComparison_B_main
-- name    : CrystallineSemistableComparison.B.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:55:04.642519+00:00
-- url     : https://prove2.me/theorems/06a17fca-8623-5dd6-8242-011f8bd095b3
-- title:
--   B: main
-- statement:
--   The B construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FirstChernCompatibleL.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FirstChernCompatibleL.lean#L10-L10

import Mathlib
import Definitions.hex_8f.hex_7e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_InWmTeichmullerSubOne
import Definitions.hex_b6.hex_d2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubsingletonH
import Definitions.hex_1b.hex_ab.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_PropsC
import Definitions.hex_7c.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FirstChernCompatibleL
import Theorems.hex_c1.hex_c1.Thm_GlobalTheory_CompanionTheory_BaseAcris_main
import Theorems.hex_a5.hex_bc.Thm_GlobalTheory_CompanionTheory_ContFn_main
import Theorems.hex_34.hex_80.Thm_GlobalTheory_CompanionTheory_ContUniv_main
import Theorems.hex_44.hex_9e.Thm_GlobalTheory_CompanionTheory_CrisCmp_main
import Theorems.hex_d6.hex_cc.Thm_GlobalTheory_CompanionTheory_DescTest_main
import Theorems.hex_33.hex_80.Thm_GlobalTheory_CompanionTheory_FilMul_main
import Theorems.hex_df.hex_a2.Thm_GlobalTheory_CompanionTheory_FirstChernComparison_main
import Theorems.hex_5b.hex_3e.Thm_GlobalTheory_CompanionTheory_LocAic_main
import Theorems.hex_42.hex_21.Thm_GlobalTheory_CompanionTheory_PDAcyc_main
import Theorems.hex_b6.hex_32.Thm_GlobalTheory_CompanionTheory_PerfFil_Expand_main
import Theorems.hex_74.hex_eb.Thm_GlobalTheory_CompanionTheory_ReesBasis_main
import Theorems.hex_bd.hex_a0.Thm_GlobalTheory_CompanionTheory_ReesDown_main
import Theorems.hex_c0.hex_df.Thm_GlobalTheory_CompanionTheory_ReesUp_main
import Theorems.hex_9d.hex_7b.Thm_GlobalTheory_CompanionTheory_SecRules_main
import Theorems.hex_17.hex_fd.Thm_GlobalTheory_CompanionTheory_TensCompl_main
import Theorems.hex_d1.hex_b9.Thm_GlobalTheory_CompanionTheory_TensOne_main
import Theorems.hex_88.hex_dd.Thm_GlobalTheory_CompanionTheory_ThetaEx_main
import Theorems.hex_45.hex_f6.Thm_GlobalTheory_CompanionTheory_ThickHom_main
import Theorems.hex_17.hex_f4.Thm_GlobalTheory_CompanionTheory_ThickLine_main
import Theorems.hex_34.hex_e1.Thm_GlobalTheory_CompanionTheory_TowerNI_main
import Theorems.hex_23.hex_1d.Thm_UpperTheory_Reformulated_B_Yra7_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.B
variable (l : ℕ) [Fact l.Prime]

theorem CrystallineSemistableComparison.B.main : Main l := by sorry
