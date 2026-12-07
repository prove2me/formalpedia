-- Prove2me | solution 2 for Rep.indBotr_indBotMk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:24:57.627685+00:00
-- url     : https://prove2.me/submissions/55fd0321-5b7e-430c-9499-fd75c497df9d

import Mathlib
import Definitions.hex_81.hex_a1.Def_GroupCohomology_TateCohomology
import Definitions.hex_46.hex_ac.Def_GroupCohomology_TateDimensionShift

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
universe u
open CategoryTheory Rep
theorem solution {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G) (g : G) (a : A) :
    A.indBotr (A.indBotMk g a) = (Finsupp.single g (1 : k)) 1 • a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
