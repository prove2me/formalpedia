-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_eS_sub_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:35:07.268134+00:00
-- url     : https://prove2.me/submissions/c50d0645-db41-41e7-a17b-3b21cf9f8b7a

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_96.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' ν : ℕ} [NeZero ν] (hn : n' = 2 * ν)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (s s' : Fin n') : (ea_eS hn s' - ea_eS hn s).val = (s'.val + n' - s.val) % n' := by
  subst hn
  have hle : s.val ≤ s'.val + 2 * ν := by have := s.isLt; omega
  show (((s'.val : ℕ) : ZMod (2 * ν)) - ((s.val : ℕ) : ZMod (2 * ν))).val = _
  rw [← ZMod.val_natCast (n := 2 * ν) (s'.val + 2 * ν - s.val)]
  congr 1
  rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
end Formalism.MainNotions.FormalGroupSystem.Pf
