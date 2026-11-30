-- Prove2me | solution 1 for SphereOddDegree.modelTopClass_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:44:21.826155+00:00
-- url     : https://prove2.me/submissions/5e95da04-9fc4-414f-8594-7c466f557e8f

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution : modelTopClass 1 = modelAlpha 1 := pow_one _
end SphereOddDegree
