-- Prove2me | solution 1 for GlobalTheory.Mem.Top.allDiv_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:11:35.676413+00:00
-- url     : https://prove2.me/submissions/f638f072-6a92-437e-8a03-f40e45395c5a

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
theorem _root_.solution {Q Q' : ∀ D : D7, Obj2 D → Prop} (hQ : ∀ D O, Q D O → Q' D O) {D : D7} {Y : Lay D} (H : allDiv Q D Y) :
    allDiv Q' D Y := fun N h => hQ _ _ (H N h)
end GlobalTheory.Mem.Top
