-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.ValuationPow.v_nonneg_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:23:15.147809+00:00
-- url     : https://prove2.me/submissions/c6b9daa4-60a1-49d9-8f92-aa0ef958b4ce

import Mathlib
import Definitions.hex_51.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_VSumPowNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf Formalism.MainNotions.N.Ln03.Pf.ValuationPow
open Finset
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))
namespace Formalism.MainNotions.N.Ln03.Pf.ValuationPow
theorem _root_.solution (w : LL) (hw : 0 < v (w - 1)) : (0 : WithTop ℚ) ≤ v w := by
  have h := AddValuation.map_add v (w - 1) 1
  rw [sub_add_cancel, AddValuation.map_one] at h
  exact le_trans (le_min hw.le le_rfl) h
end Formalism.MainNotions.N.Ln03.Pf.ValuationPow
