-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.clause1_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-11T05:00:43.053474+00:00
-- url     : https://prove2.me/submissions/76f48a73-ea87-4dbe-a706-952b8eb12221

import Definitions.hex_24.hex_49.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_BoundedOperators
import Definitions.hex_46.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KFinDensePf
import Definitions.hex_35.hex_af.Def_Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_PCDense
import Definitions.hex_51.hex_6d.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_HarishChandraThirdIndefiniteUnitary
import Theorems.hex_a6.hex_3e.Thm_CompanionTheory_D_gk_HC_harish_chandra_descent
import Theorems.hex_71.hex_0e.Thm_CompanionTheory_D_gk_HC_harish_chandra_first_clause
import Theorems.hex_dd.hex_b9.Thm_CompanionTheory_D_gk_HC_kfinDense_UJC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
namespace CompanionTheory.D.gk.HC
theorem _root_.solution (hS : KFSm) (hW : IntWts) (hI : UIrr) (hA : UAdm) : Clause1 :=
  harish_chandra_first_clause (fun _ _ _ _ _ _ _ hσ _ => kfinDense_UJC hσ) hS hW hI hA harish_chandra_descent
end CompanionTheory.D.gk.HC
