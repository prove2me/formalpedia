-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafFreeCok_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:00:38.997351+00:00
-- url     : https://prove2.me/submissions/3476a344-23a6-4cd1-aad2-809ea5408e58

import Definitions.hex_6a.hex_6f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSheafCut
import Definitions.hex_04.hex_56.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPf
import Theorems.hex_b7.hex_b5.Thm_LateralTheory_CohomologicalPurity_isIso_cokernel_map_of_etale_local_iso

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
theorem _root_.solution (hS : LeafFreeCokSurj) (hI : LeafFreeCokInj) : LeafFreeCok := by
  intro R _ A' B' A B i' i a b w h1 h2 h3
  apply isIso_cokernel_map_of_etale_local_iso
  have := hS R i' i a b w h2
  have := hI R i' i a b w h1 h3
  exact GrothendieckTopology.W_of_isLocallyBijective _ _
end LateralTheory.CohomologicalPurity
