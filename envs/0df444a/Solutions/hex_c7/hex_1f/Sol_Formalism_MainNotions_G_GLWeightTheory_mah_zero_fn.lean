-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mah_zero_fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:32:38.862642+00:00
-- url     : https://prove2.me/submissions/32e98ed2-c184-408a-8a4f-9a07032557b0

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Theorems.hex_78.hex_77.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (j : ℕ) : mah (fun _ => (0 : ℚ)) j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [mah_succ, fwdDiff_const]; exact ih
end Formalism.MainNotions.G.GLWeightTheory
