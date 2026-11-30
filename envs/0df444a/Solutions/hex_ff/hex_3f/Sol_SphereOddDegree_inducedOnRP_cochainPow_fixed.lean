-- Prove2me | solution 1 for SphereOddDegree.inducedOnRP_cochainPow_fixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:50:58.935311+00:00
-- url     : https://prove2.me/submissions/157c775d-f715-4608-b2fb-a41fe436f368

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Theorems.hex_0d.hex_03.Thm_SphereOddDegree_cochainPow_fixed


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (φ : singularCochainGroup (ZMod 2) (TopCat.of (RP n)) 1)
    (hφ : cochainPullback (TopCat.ofHom (inducedOnRP f hf)) 1 φ = φ) (k : ℕ) :
    cochainPullback (TopCat.ofHom (inducedOnRP f hf)) k (cochainPow φ k)
      = cochainPow φ k :=
  cochainPow_fixed (TopCat.ofHom (inducedOnRP f hf)) φ hφ k
end SphereOddDegree
