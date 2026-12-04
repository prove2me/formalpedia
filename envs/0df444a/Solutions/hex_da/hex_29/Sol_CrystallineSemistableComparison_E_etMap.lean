-- Prove2me | solution 1 for CrystallineSemistableComparison.E.etMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:05:10.505378+00:00
-- url     : https://prove2.me/submissions/17bd4c80-4a0c-481f-979e-c308a919a9d3

import Mathlib
import Definitions.hex_7b.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleChernClassEqKummerClass
import Definitions.hex_ef.hex_9e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_Inputs
import Definitions.hex_3f.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ForE
import Definitions.hex_e0.hex_ec.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernUnique
import Theorems.hex_45.hex_ff.Thm_CrystallineSemistableComparison_E_Main_etale_comparison_map
import Theorems.hex_22.hex_d8.Thm_CrystallineSemistableComparison_E_etIn
import Theorems.hex_15.hex_6b.Thm_CrystallineSemistableComparison_R_forE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.E
namespace CrystallineSemistableComparison.E
theorem _root_.solution (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) : EtMap l K :=
  Main.etale_comparison_map etIn l (CrystallineSemistableComparison.R.forE l) K
end CrystallineSemistableComparison.E
