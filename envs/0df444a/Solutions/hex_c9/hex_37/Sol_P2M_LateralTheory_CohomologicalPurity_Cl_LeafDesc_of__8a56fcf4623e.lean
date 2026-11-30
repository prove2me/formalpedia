-- Prove2me | solution 1 for P2M_LateralTheory_CohomologicalPurity_Cl_LeafDesc_of__8a56fcf4623e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:06:32.482291+00:00
-- url     : https://prove2.me/submissions/ab8bc74c-e52e-4c1c-9f94-38733f74d264

import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
import Definitions.hex_6c.hex_33.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPfGlue
import Theorems.hex_8d.hex_b1.Thm_LateralTheory_CohomologicalPurity_Cl_LeafPcGlue_pf
import Theorems.hex_17.hex_c3.Thm_LateralTheory_CohomologicalPurity_Cl_LeafDesc_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution (hD : LeafDict) (hF : LeafFlq) (hS : LeafDescOSep) (hG : LeafDescOGlue) : LeafDesc :=
  LeafDesc_of hD hF hS hG LeafPcGlue_pf
end LateralTheory.CohomologicalPurity.Cl
