-- Prove2me | solution 1 for P2M_LateralTheory_CohomologicalPurity_DictPf_LeafDict_of__d0035c9fa183
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:03:17.847675+00:00
-- url     : https://prove2.me/submissions/17cc6349-cdf6-443c-9e83-65534664e3a1

import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
import Definitions.hex_13.hex_b1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPfDbl
import Theorems.hex_60.hex_d0.Thm_LateralTheory_CohomologicalPurity_DictPf_LeafDbl_pf
import Theorems.hex_ab.hex_6c.Thm_LateralTheory_CohomologicalPurity_DictPf_LeafDict_of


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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf
namespace LateralTheory.CohomologicalPurity.DictPf
theorem _root_.solution (hD : Cl.LeafDisc) (hE : LeafEv) (hP : LeafPair) : Cl.LeafDict := LeafDict_of hD hE hP LeafDbl_pf
end LateralTheory.CohomologicalPurity.DictPf
