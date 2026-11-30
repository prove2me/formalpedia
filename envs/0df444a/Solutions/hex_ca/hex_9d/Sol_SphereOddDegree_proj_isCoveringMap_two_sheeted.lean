-- Prove2me | solution 1 for SphereOddDegree.proj_isCoveringMap_two_sheeted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:20:39.659133+00:00
-- url     : https://prove2.me/submissions/0246cf46-db36-4fbd-bc26-334130798af3

import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Mathlib.Topology.Covering.Quotient
import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Theorems.hex_77.hex_d2.Thm_SphereOddDegree_proj_isCoveringMap
import Theorems.hex_70.hex_e9.Thm_SphereOddDegree_proj_fiber_encard_eq_two


set_option autoImplicit true
noncomputable section
open SphereOddDegree
attribute [local instance] SphereOddDegree.antipodalSMul
attribute [local instance] SphereOddDegree.antipodalMulAction
attribute [local instance] SphereOddDegree.antipodalContinuousConstSMul
attribute [local instance] SphereOddDegree.antipodalIsCancelSMul
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    IsCoveringMap (proj n : Sphere n → RP n) ∧
      ∀ q : RP n, (proj n ⁻¹' {q}).encard = 2 :=
  ⟨proj_isCoveringMap n, proj_fiber_encard_eq_two⟩
end SphereOddDegree
