-- Prove2me | solution 1 for PositivityTheory.v8.KStability.kStability
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:36:48.740701+00:00
-- url     : https://prove2.me/submissions/89187d5c-0e12-4330-95d8-c9cf643b2d26

import Definitions.hex_b0.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_HomologicalStabilityTheorem
import Definitions.hex_e1.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_KStability
import Theorems.hex_09.hex_0f.Thm_GlobalTheory_HomStab_kStability_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace PositivityTheory.v8.KStability
theorem _root_.solution : UpperTheory.V.Published.KStability :=
  GlobalTheory.HomStab.kStability_main
end PositivityTheory.v8.KStability
