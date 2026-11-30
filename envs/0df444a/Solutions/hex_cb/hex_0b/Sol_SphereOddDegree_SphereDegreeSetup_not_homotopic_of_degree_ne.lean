-- Prove2me | solution 1 for SphereOddDegree.SphereDegreeSetup.not_homotopic_of_degree_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:06:55.685501+00:00
-- url     : https://prove2.me/submissions/fd243db3-0ba1-4eaf-9519-9688e0194025

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Theorems.hex_83.hex_91.Thm_SphereOddDegree_SphereDegreeSetup_degree_homotopy

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)
namespace SphereOddDegree.SphereDegreeSetup
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n)
    {f g : C(Sphere n, Sphere n)} (h : S.degree hn f ≠ S.degree hn g) :
    ¬ ContinuousMap.Homotopic f g :=
  fun hh => h (S.degree_homotopy hn hh)
end SphereOddDegree.SphereDegreeSetup
