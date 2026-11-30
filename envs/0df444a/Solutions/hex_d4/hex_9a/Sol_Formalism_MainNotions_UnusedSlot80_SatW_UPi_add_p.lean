-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.SatW.UPi.add_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:26:57.49289+00:00
-- url     : https://prove2.me/submissions/33312b90-2e16-4bfb-a313-730297b27a8a

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {O : Type} [CommRing O] {n : ℕ}
namespace Formalism.MainNotions.UnusedSlot80.SatW
namespace UPi
theorem _root_.solution {p : ℕ} {g : LetA O n} (hg : UPi p g) : UPi p (g + ((p : ℕ) : LetA O n)) := by
  obtain ⟨u, m, r, rfl⟩ := hg
  exact ⟨u, m, r + 1, by ring⟩
end UPi
end Formalism.MainNotions.UnusedSlot80.SatW
