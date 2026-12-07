-- Prove2me | solution 2 for SphereOddDegree.odd_iff_not_even
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:17.457703+00:00
-- url     : https://prove2.me/submissions/3acfb641-c6d9-4955-a6ed-f4753a333087

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
theorem solution (z : ℤ) : Odd z ↔ ¬ Even z := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
