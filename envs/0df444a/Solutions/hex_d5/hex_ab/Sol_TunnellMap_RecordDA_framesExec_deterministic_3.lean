-- Prove2me | solution 3 for TunnellMap.RecordDA.framesExec_deterministic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:13.241598+00:00
-- url     : https://prove2.me/submissions/13f5f2d8-d938-4ce4-a255-15c9679d146b

import Definitions.hex_b6.hex_0b.Def_TunnellMap_ComputableRoster
import Definitions.hex_ab.hex_42.Def_TunnellMap_InverseByRerun
import Definitions.hex_f8.hex_1a.Def_TunnellMap_LagrangeGauss
import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Definitions.hex_01.hex_82.Def_TunnellMap_ComputablePipeline
set_option autoImplicit true
open TunnellMap
open TunnellMap.RecordDA
open OrderedGenerator BlockGen
variable {n : ℤ}
theorem solution (hsq hsq' : Squarefree n) :
    framesExec hsq = framesExec hsq' := by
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
  | (try unfold framesExec; first | rfl | ring | abel | norm_num | simp_all | grind)
