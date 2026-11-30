-- Prove2me | solution 1 for SphereOddDegree.modelTopClass_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:44:09.359967+00:00
-- url     : https://prove2.me/submissions/11c877aa-89fd-4ff4-8468-e73d4ebf82ff

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Theorems.hex_27.hex_e0.Thm_SphereOddDegree_GradedCupPullback_pow_zero
attribute [local simp] SphereOddDegree.GradedCupPullback.pow_zero



set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution : modelTopClass 0 = 1 := pow_zero _
end SphereOddDegree
