-- Prove2me | solution 1 for SphereOddDegree.spherePullback_eq_of_homotopic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:50:49.157358+00:00
-- url     : https://prove2.me/submissions/87b7d465-e4a1-426a-880c-f6fe6127edb4

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Theorems.hex_5e.hex_ec.Thm_SphereOddDegree_singularCohomologyZMod2_map_eq_of_homotopic_continuousMap


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    {f g : C(Sphere n, Sphere n)} (h : ContinuousMap.Homotopic f g) (k : ℕ) :
    spherePullback f k = spherePullback g k := by
  unfold spherePullback
  exact singularCohomologyZMod2_map_eq_of_homotopic_continuousMap
    (X := TopCat.of (Sphere n)) (Y := TopCat.of (Sphere n)) (f := f) (g := g) k h
end SphereOddDegree
