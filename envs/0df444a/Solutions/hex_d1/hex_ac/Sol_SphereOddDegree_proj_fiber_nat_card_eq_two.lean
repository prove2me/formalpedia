-- Prove2me | solution 1 for SphereOddDegree.proj_fiber_nat_card_eq_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:52:47.614473+00:00
-- url     : https://prove2.me/submissions/3dbd5a68-014d-49ff-9d40-951e3a5ba03d

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_43.hex_9d.Thm_SphereOddDegree_proj_fiber_ncard_eq_two

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (q : RP n) :
    Nat.card (proj n ⁻¹' {q}) = 2 := by
  rw [Nat.card_coe_set_eq]
  exact proj_fiber_ncard_eq_two q
end SphereOddDegree
