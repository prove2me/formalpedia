-- Prove2me | solution 1 for CrystallineSemistableComparison.B.compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T08:21:08.403778+00:00
-- url     : https://prove2.me/submissions/18fe5143-630a-4439-aa4d-db919b256560

import Mathlib
import Definitions.hex_8f.hex_7e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_InWmTeichmullerSubOne
import Definitions.hex_b6.hex_d2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubsingletonH
import Definitions.hex_1b.hex_ab.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_PropsC
import Definitions.hex_7c.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FirstChernCompatibleL
import Theorems.hex_43.hex_7c.Thm_CrystallineSemistableComparison_B_P_cp_cmp
import Theorems.hex_92.hex_d8.Thm_CrystallineSemistableComparison_B_P_cp_cup
import Theorems.hex_91.hex_df.Thm_CrystallineSemistableComparison_B_P_cp_gal
import Theorems.hex_00.hex_c2.Thm_CrystallineSemistableComparison_B_P_cp_one
import Theorems.hex_41.hex_b3.Thm_CrystallineSemistableComparison_B_P_cp_phi
import Theorems.hex_52.hex_0a.Thm_CrystallineSemistableComparison_B_P_cp_pull
import Theorems.hex_54.hex_3e.Thm_CrystallineSemistableComparison_B_P_cp_red
import Theorems.hex_5b.hex_89.Thm_CrystallineSemistableComparison_B_P_cp_red_fil
import Theorems.hex_da.hex_41.Thm_CrystallineSemistableComparison_B_P_cp_smul_fil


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
theorem _root_.solution : Compat l :=
  ⟨P.cp_red, P.cp_gal, P.cp_phi, P.cp_pull, P.cp_cmp, P.cp_cup, P.cp_one, P.cp_red_fil, P.cp_smul_fil⟩
end CrystallineSemistableComparison.B
