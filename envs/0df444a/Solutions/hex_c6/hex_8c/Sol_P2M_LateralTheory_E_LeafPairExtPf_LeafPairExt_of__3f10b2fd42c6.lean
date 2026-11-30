-- Prove2me | solution 1 for P2M_LateralTheory_E_LeafPairExtPf_LeafPairExt_of__3f10b2fd42c6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:14:06.527232+00:00
-- url     : https://prove2.me/submissions/b623c62e-39c9-4ba0-95d8-a2ab62305ab5

import Definitions.hex_30.hex_6c.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitPairGPf
import Definitions.hex_16.hex_c2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPf
import Definitions.hex_ec.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafPairExtPf
import Theorems.hex_45.hex_be.Thm_LateralTheory_E_LeafPairExtPf_LeafPairExt_of
import Theorems.hex_55.hex_54.Thm_LateralTheory_E_LeafPairExtPf_etale_twist_action_induces_single_complex_pairing_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafPairExtPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafUnitPairGPf
namespace LateralTheory.E.LeafPairExtPf
theorem _root_.solution (h2 : LeafExtAlongAug) : LeafPairExt := LeafPairExt_of etale_twist_action_induces_single_complex_pairing_holds h2
end LateralTheory.E.LeafPairExtPf
