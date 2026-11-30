-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.cr_ht_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:02:24.265545+00:00
-- url     : https://prove2.me/submissions/29f0cd63-4a9c-4e4f-8346-ccbaedbeb3af

import Definitions.hex_38.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_V2repResIsGLRep
import Definitions.hex_1c.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrRootMem
import Theorems.hex_86.hex_a7.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_ht_zero
import Theorems.hex_4c.hex_4a.Thm_Formalism_MainNotions_G_GLWeightTheory_v2rep_ht_root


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
variable {n : ℕ}
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (a b : Fin n) (h : a < b) : 0 < weightHeight' (rootW a b) := by
  have := v2rep_ht_root (0 : Fin n → ℤ) a b h
  rwa [zero_add, cr_ht_zero] at this
end Formalism.MainNotions.G.GLWeightTheory
