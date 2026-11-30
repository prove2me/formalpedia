-- Prove2me | solution 1 for SphereOddDegree.intCast_zmodTwo_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:43:00.233346+00:00
-- url     : https://prove2.me/submissions/72b0c880-3a87-47a8-8ec7-f9d698049935

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (z w : ℤ) :
    ((z * w : ℤ) : ZMod 2) = (z : ZMod 2) * (w : ZMod 2) := by
  push_cast; ring
end SphereOddDegree
