-- Prove2me | solution 1 for SphereOddDegree.inducedOnRPPullback_rpAlpha
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:23:34.46285+00:00
-- url     : https://prove2.me/submissions/63a5e054-844e-4e3d-80bf-79bbf205b490

import Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Theorems.hex_4a.hex_cb.Thm_SphereOddDegree_inducedOnRPPullback_rpAlphaOfFunctional

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) (m : MonodromyFunctional n)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f) :
    (inducedOnRPPullback f hf 1).hom (rpAlpha n m) = rpAlpha n m :=
  inducedOnRPPullback_rpAlphaOfFunctional n f hf m.g (m.invariant f hf)
end SphereOddDegree
