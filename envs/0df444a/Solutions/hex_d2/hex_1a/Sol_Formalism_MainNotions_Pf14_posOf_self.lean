-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.posOf_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:36:17.59413+00:00
-- url     : https://prove2.me/submissions/ab12c79b-07e6-478b-bc9c-76518ab3f473

import Definitions.hex_7a.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SPtrueHom
import Definitions.hex_4a.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GainBoundAt
import Definitions.hex_63.hex_58.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SPbound
import Theorems.hex_7f.hex_e3.Thm_Formalism_MainNotions_Pf14_posOf_val
import Theorems.hex_c7.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' : ℕ} [NeZero n']
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (s : Fin n') : posOf n' (s.val : ℤ) = s := by
  apply Fin.ext
  have h := posOf_val (n' := n') (s.val : ℤ)
  have hs := s.isLt
  have : ((s.val : ℤ) % (n' : ℤ)) = s.val := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hs)
  omega
end Formalism.MainNotions.Pf14
