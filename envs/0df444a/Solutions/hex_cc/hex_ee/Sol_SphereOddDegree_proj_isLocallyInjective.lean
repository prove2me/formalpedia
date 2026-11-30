-- Prove2me | solution 1 for SphereOddDegree.proj_isLocallyInjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:19:21.61914+00:00
-- url     : https://prove2.me/submissions/e8d53bac-2ec3-4842-876c-313c00e7fa30

import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Mathlib.Topology.Covering.Quotient
import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Theorems.hex_0e.hex_d7.Thm_SphereOddDegree_proj_isLocalHomeomorph

set_option autoImplicit true
noncomputable section
open SphereOddDegree
attribute [local instance] SphereOddDegree.antipodalSMul
attribute [local instance] SphereOddDegree.antipodalMulAction
attribute [local instance] SphereOddDegree.antipodalContinuousConstSMul
attribute [local instance] SphereOddDegree.antipodalIsCancelSMul
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    IsLocallyInjective (proj n : Sphere n → RP n) :=
  (proj_isLocalHomeomorph n).isLocallyInjective
end SphereOddDegree
