-- Prove2me | solution 3 for GlobalTheory.Mem.Top.layObj_ofPt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:07:27.691309+00:00
-- url     : https://prove2.me/submissions/df7dfacb-c495-49a3-a1ed-1864fb5cc061

import Mathlib
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_4a.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PointPropertyEqSizeFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField
theorem solution {C : FC} (p : Pt C) : layObj (Lay.ofPt p) = pointObj p := by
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
  | (try unfold layObj; try unfold Lay.ofPt; try unfold pointObj; first | rfl | ring | abel | norm_num | simp_all | grind)
