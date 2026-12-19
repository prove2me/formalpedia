-- Prove2me | solution 1 for CrystallineSemistableComparison.B.compatH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T08:19:11.005916+00:00
-- url     : https://prove2.me/submissions/8e5dae41-8a85-4f27-8c93-ac36c9c029f4

import Mathlib
import Definitions.hex_8f.hex_7e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_InWmTeichmullerSubOne
import Definitions.hex_b6.hex_d2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubsingletonH
import Definitions.hex_1b.hex_ab.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_PropsC
import Definitions.hex_7c.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FirstChernCompatibleL
import Theorems.hex_5b.hex_73.Thm_CrystallineSemistableComparison_B_P_ch_cmp
import Theorems.hex_e3.hex_f1.Thm_CrystallineSemistableComparison_B_P_ch_cup
import Theorems.hex_8f.hex_f1.Thm_CrystallineSemistableComparison_B_P_ch_gal
import Theorems.hex_cf.hex_a7.Thm_CrystallineSemistableComparison_B_P_ch_one
import Theorems.hex_bc.hex_c4.Thm_CrystallineSemistableComparison_B_P_ch_phi
import Theorems.hex_29.hex_5e.Thm_CrystallineSemistableComparison_B_P_ch_pull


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
namespace CrystallineSemistableComparison.B
theorem _root_.solution : CompatH l := ⟨P.ch_gal, P.ch_phi, P.ch_pull, P.ch_cup, P.ch_one, P.ch_cmp⟩
end CrystallineSemistableComparison.B
