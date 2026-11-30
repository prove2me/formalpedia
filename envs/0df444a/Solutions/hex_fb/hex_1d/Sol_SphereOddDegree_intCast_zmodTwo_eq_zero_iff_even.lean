-- Prove2me | solution 1 for SphereOddDegree.intCast_zmodTwo_eq_zero_iff_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:44:21.493327+00:00
-- url     : https://prove2.me/submissions/1ea9c06b-9f4c-4cc2-880e-709aad6aecd9

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (z : ℤ) : (z : ZMod 2) = 0 ↔ Even z := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.even_iff]; omega
end SphereOddDegree
