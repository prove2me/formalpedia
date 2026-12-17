-- Prove2me | solution 1 for GlobalTheory.toroidalChartsForFan_of_toroidalForFanKS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:28:35.567088+00:00
-- url     : https://prove2.me/submissions/71218a9a-cdb0-4ff1-b44c-ed2656bedd7f

import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToroidalChartsForFanOfToroidalForFanKS
import Theorems.hex_66.hex_22.Thm_GlobalTheory_Published_ToroidalForFanKS_toroidalChartsForFan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    GlobalTheory.Published.ToroidalForFanKS → GlobalTheory.Published.ToroidalChartsForFan :=
  fun h => h.toroidalChartsForFan
end GlobalTheory
