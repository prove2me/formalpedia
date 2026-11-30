-- Prove2me | solution 1 for Formalism.MainNotions.G.ExtremalProjector.dn_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:25:14.108433+00:00
-- url     : https://prove2.me/submissions/78b719c6-acf4-4257-997d-be30411be088

import Definitions.hex_96.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_PfTrunc
import Definitions.hex_3c.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_ProjectorCoeffSuccIndex
import Theorems.hex_17.hex_01.Thm_Formalism_MainNotions_G_ExtremalProjector_dn_eq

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
open scoped Nat
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.G.ExtremalProjector
theorem _root_.solution (c k : ℕ) : 0 < dn c k := by
  rw [dn_eq]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.factorial_pos k)
end Formalism.MainNotions.G.ExtremalProjector
