-- Prove2me | solution 1 for SphereOddDegree.Odd.intCast_zmodTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:50:29.086178+00:00
-- url     : https://prove2.me/submissions/fef87bbd-e48a-454c-a0fb-b7db9deacbd6

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Theorems.hex_7b.hex_1c.Thm_SphereOddDegree_intCast_zmodTwo_eq_one_iff_odd

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
namespace Odd
theorem _root_.solution {z : ℤ} (h : Odd z) : (z : ZMod 2) = 1 :=
  (intCast_zmodTwo_eq_one_iff_odd z).mpr h
end Odd
end SphereOddDegree
