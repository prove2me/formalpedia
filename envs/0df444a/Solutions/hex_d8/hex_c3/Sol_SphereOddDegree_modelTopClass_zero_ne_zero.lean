-- Prove2me | solution 1 for SphereOddDegree.modelTopClass_zero_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:40:02.639206+00:00
-- url     : https://prove2.me/submissions/fc3baf83-866a-473a-afd4-d3c476dfb586

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Theorems.hex_3c.hex_1c.Thm_SphereOddDegree_modelTopClass_ne_zero

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution : modelTopClass 0 ≠ 0 := modelTopClass_ne_zero 0
end SphereOddDegree
