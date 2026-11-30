-- Prove2me | solution 1 for GlobalTheory.Mem.Top.allDiv_and_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:12:40.819262+00:00
-- url     : https://prove2.me/submissions/4746fa6f-684d-4d1d-b33a-edf7de3965d1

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
namespace GlobalTheory.Mem.Top
theorem _root_.solution (Q Q' : ∀ D : D7, Obj2 D → Prop) (D : D7) (Y : Lay D) :
    allDiv (fun D O => Q D O ∧ Q' D O) D Y ↔ allDiv Q D Y ∧ allDiv Q' D Y :=
  ⟨fun H => ⟨fun N h => (H N h).1, fun N h => (H N h).2⟩, fun H N h => ⟨H.1 N h, H.2 N h⟩⟩
end GlobalTheory.Mem.Top
