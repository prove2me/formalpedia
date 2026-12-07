-- Prove2me | solution 2 for GlobalTheory.Mem.Top.Obj2.tr_tr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:36:13.988853+00:00
-- url     : https://prove2.me/submissions/7563be3a-a7f5-4262-8399-3ef55087d08d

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
theorem solution {D : D7} (O : Obj2 D) (N N' : ∀ u, Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) (h h' : D.what₂.Word → ℝ) :
    (O.tr N h).tr N' h' = O.tr N' h' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
