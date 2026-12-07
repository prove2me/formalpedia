-- Prove2me | solution 2 for SphereOddDegree.classifyingHomAb_comp_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:21:39.495781+00:00
-- url     : https://prove2.me/submissions/2492fac7-e746-4638-b89e-1d891ff6a7d3

import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory
theorem solution (n : ℕ) (x : RP n) :
    (classifyingHomAb n x).comp Abelianization.of = classifyingHom n x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
