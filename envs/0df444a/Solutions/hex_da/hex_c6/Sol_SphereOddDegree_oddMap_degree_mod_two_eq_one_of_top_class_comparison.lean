-- Prove2me | solution 1 for SphereOddDegree.oddMap_degree_mod_two_eq_one_of_top_class_comparison
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:31:49.326673+00:00
-- url     : https://prove2.me/submissions/022c5774-c6ed-4caf-b459-caf9fee10440

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Theorems.hex_2f.hex_87.Thm_SphereOddDegree_spherePullback_fixes_projPullback

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    (e : SphereTopHomologyIso n) (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (a : rpCohomology n n)
    (hfix : inducedOnRPPullback f hf n a = a)
    (hne : projPullback n n a ≠ 0)
    (hcmp : spherePullback f n (projPullback n n a) = projPullback n n a →
            projPullback n n a ≠ 0 → (degreeOfIso e f : ZMod 2) = 1) :
    (degreeOfIso e f : ZMod 2) = 1 :=
  hcmp (spherePullback_fixes_projPullback f hf a hfix) hne
end SphereOddDegree
