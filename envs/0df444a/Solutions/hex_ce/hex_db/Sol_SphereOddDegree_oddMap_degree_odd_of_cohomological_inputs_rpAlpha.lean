-- Prove2me | solution 1 for SphereOddDegree.oddMap_degree_odd_of_cohomological_inputs_rpAlpha
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:06:17.693457+00:00
-- url     : https://prove2.me/submissions/04c037d8-10eb-4f18-a3b2-12ea3165103a

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Theorems.hex_ef.hex_5c.Thm_SphereOddDegree_oddMap_degree_odd_of_cohomological_inputs
import Theorems.hex_fa.hex_41.Thm_SphereOddDegree_inducedOnRPPullback_rpAlpha


set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    (e : SphereTopHomologyIso n) (m : MonodromyFunctional n)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (alphaPow : rpCohomology n n)
    (hpow : inducedOnRPPullback f hf 1 (rpAlpha n m) = rpAlpha n m →
            inducedOnRPPullback f hf n alphaPow = alphaPow)
    (hne : projPullback n n alphaPow ≠ 0)
    (hcmp : spherePullback f n (projPullback n n alphaPow) = projPullback n n alphaPow →
            projPullback n n alphaPow ≠ 0 → (degreeOfIso e f : ZMod 2) = 1) :
    Odd (degreeOfIso e f) :=
  oddMap_degree_odd_of_cohomological_inputs e f hf (rpAlpha n m) alphaPow
    (inducedOnRPPullback_rpAlpha n m f hf) hpow hne hcmp
end SphereOddDegree
