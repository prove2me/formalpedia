-- Prove2me | solution 1 for SphereOddDegree.oddMap_degreePos_odd_final
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:35:53.949129+00:00
-- url     : https://prove2.me/submissions/ea578229-2212-4a70-a55f-546fd178a93c

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
import Theorems.hex_61.hex_cf.Thm_SphereOddDegree_oddMap_degree_odd_final


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (o : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n)
    (hcmp : ModTwoTopClassComparison (o.iso n hn)) (htop : OddMapFixesTopClass n)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f) :
    Odd (degreePos o hn f) :=
  oddMap_degree_odd_final (o.iso n hn) hcmp htop f hf
end SphereOddDegree
