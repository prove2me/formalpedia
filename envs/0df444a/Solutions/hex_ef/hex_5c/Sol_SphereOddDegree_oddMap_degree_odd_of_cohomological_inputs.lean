-- Prove2me | solution 1 for SphereOddDegree.oddMap_degree_odd_of_cohomological_inputs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:44:32.571386+00:00
-- url     : https://prove2.me/submissions/a1700643-6570-4909-b213-4023d6c5e530

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Theorems.hex_8e.hex_2c.Thm_SphereOddDegree_oddMap_degree_odd_of_top_class_comparison

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    (e : SphereTopHomologyIso n) (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (alpha : rpCohomology n 1) (alphaPow : rpCohomology n n)
    (hα_fixed : inducedOnRPPullback f hf 1 alpha = alpha)
    (hpow : inducedOnRPPullback f hf 1 alpha = alpha →
            inducedOnRPPullback f hf n alphaPow = alphaPow)
    (hne : projPullback n n alphaPow ≠ 0)
    (hcmp : spherePullback f n (projPullback n n alphaPow) = projPullback n n alphaPow →
            projPullback n n alphaPow ≠ 0 → (degreeOfIso e f : ZMod 2) = 1) :
    Odd (degreeOfIso e f) :=
  oddMap_degree_odd_of_top_class_comparison e f hf alphaPow (hpow hα_fixed) hne hcmp
end SphereOddDegree
