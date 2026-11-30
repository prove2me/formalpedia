-- Prove2me | solution 1 for Formalism.ExponentWindows.E.CL.levelCond_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:53:14.783338+00:00
-- url     : https://prove2.me/submissions/46b48aa4-afc0-4764-a50d-d9658f1601a6

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.CL
open PowerSeries
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.CL
theorem _root_.solution {r : ℕ} (ϖ : O) (p : PowerSeries O) (H b : ℕ) (k : Kind)
    (V : Submodule O (Fin r → O)) : LevelCond ϖ p H b k V 0 := by
  cases k
  · exact ⟨0, 0, by simp⟩
  · exact ⟨0, 0, 0, Submodule.zero_mem _, by simp⟩
  · exact ⟨0, 0, 0, Submodule.zero_mem _, by simp⟩
end Formalism.ExponentWindows.E.CL
