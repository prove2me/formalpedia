-- Prove2me | solution 1 for SphereOddDegree.projLiftPath_lifts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:07:25.937932+00:00
-- url     : https://prove2.me/submissions/0e62497a-e210-49bd-8621-59272d97f4ec

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Theorems.hex_77.hex_d2.Thm_SphereOddDegree_proj_isCoveringMap


set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
variable (n : ℕ) (γ : C(unitInterval, RP n)) (e : Sphere n) (h : γ 0 = proj n e)
namespace SphereOddDegree
theorem _root_.solution : proj n ∘ projLiftPath n γ e h = γ :=
  (proj_isCoveringMap n).liftPath_lifts γ e h
end SphereOddDegree
