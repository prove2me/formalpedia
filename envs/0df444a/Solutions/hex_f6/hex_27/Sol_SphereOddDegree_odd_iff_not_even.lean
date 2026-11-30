-- Prove2me | solution 1 for SphereOddDegree.odd_iff_not_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:48.152352+00:00
-- url     : https://prove2.me/submissions/74390f6f-3492-46eb-976a-e440ec006657

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (z : ℤ) : Odd z ↔ ¬ Even z :=
  Int.not_even_iff_odd.symm
end SphereOddDegree
