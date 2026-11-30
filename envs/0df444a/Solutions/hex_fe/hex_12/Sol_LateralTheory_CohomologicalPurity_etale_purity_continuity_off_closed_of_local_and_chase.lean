-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.etale_purity_continuity_off_closed_of_local_and_chase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:13:20.980287+00:00
-- url     : https://prove2.me/submissions/1e3bc4d9-d09e-4735-ade0-4a480d94e366

import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf
import Definitions.hex_fa.hex_7d.Def_Development_EtaleCohomology_CohomologicalPurity_EtalePurityContinuityOffClosedOfLocalAndChase
import Theorems.hex_a2.hex_5c.Thm_LateralTheory_CohomologicalPurity_pairFiveS
import Theorems.hex_32.hex_55.Thm_LateralTheory_CohomologicalPurity_etale_complement_continuity_induction_of_localization_and_pair_lemmas


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution (hL : OffContLoc) (hG : OffChaseGeo) : OffContStep :=
  etale_complement_continuity_induction_of_localization_and_pair_lemmas hL pairFiveS hG
end LateralTheory.CohomologicalPurity
