-- Prove2me | solution 2 for GlobalTheory.Mem.Top.ofObj_ofPt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:15:35.750673+00:00
-- url     : https://prove2.me/submissions/7aa04af6-4d80-4fc8-9097-5210bcd94c13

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
theorem solution {C : FC} (p : Pt C) : ofObj (Obj.ofPt p) = pointObj p := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
