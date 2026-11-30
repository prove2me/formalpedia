-- Prove2me | solution 1 for SphereOddDegree.inducedOnRPPullback_cup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:57:13.366077+00:00
-- url     : https://prove2.me/submissions/24903401-25a8-4883-aafd-914ced70978f

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Theorems.hex_54.hex_12.Thm_SphereOddDegree_cohPullback_cupZMod2


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (p q : ℕ) (a : rpCohomology n p) (b : rpCohomology n q) :
    (inducedOnRPPullback f hf (p + q)).hom (cupZMod2 a b)
      = cupZMod2 ((inducedOnRPPullback f hf p).hom a) ((inducedOnRPPullback f hf q).hom b) :=
  cohPullback_cupZMod2 (TopCat.ofHom (inducedOnRP f hf)) p q a b
end SphereOddDegree
