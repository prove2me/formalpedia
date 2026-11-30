-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.ne_zero_of_val_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:23:07.210297+00:00
-- url     : https://prove2.me/submissions/8a1a18d5-019d-4d55-ba7e-b435dafe050c

import Mathlib
import Definitions.hex_a6.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LeValOneAddPowSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
variable {LL : Type*} [Field LL] (v : AddValuation LL (WithTop ℚ))
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
theorem _root_.solution {x : LL} (hx : v x = 0) : x ≠ 0 := by
  rintro rfl
  rw [AddValuation.map_zero] at hx
  simp at hx
end Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
