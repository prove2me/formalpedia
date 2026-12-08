-- Prove2me | solution 3 for Rep.indBotr_indBotMk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:19.468286+00:00
-- url     : https://prove2.me/submissions/9682429a-f4a1-4698-a740-2aaf24cd15ae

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
