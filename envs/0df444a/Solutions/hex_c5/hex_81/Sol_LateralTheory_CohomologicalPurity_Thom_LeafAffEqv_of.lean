-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.LeafAffEqv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:08:16.024467+00:00
-- url     : https://prove2.me/submissions/ed6dd254-b1d4-4cc4-898c-55be4b91fe60

import Definitions.hex_4b.hex_c5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPBPf
import Definitions.hex_4e.hex_4a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAffEqvPf
import Theorems.hex_55.hex_9d.Thm_LateralTheory_CohomologicalPurity_Thom_chainsIso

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
namespace LateralTheory.CohomologicalPurity.Thom
theorem _root_.solution : LeafAffEqv := by
  intro hA1 q _ E E' e h i n
  have := chainsIso (ZMod q) e h
  exact hA1 (ZMod q) ((chains (ZMod q)).map e) (tw q i) n
end LateralTheory.CohomologicalPurity.Thom
