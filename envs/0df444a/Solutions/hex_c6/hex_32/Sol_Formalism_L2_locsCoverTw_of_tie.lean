-- Prove2me | solution 1 for Formalism.L2.locsCoverTw_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:02:27.107801+00:00
-- url     : https://prove2.me/submissions/ce1e40ae-be57-4826-a127-b1162806946b

import Definitions.hex_33.hex_93.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HeckeStdTwOfStd
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Theorems.hex_ce.hex_88.Thm_Formalism_L2_gens_hypsTw
import Theorems.hex_69.hex_84.Thm_Formalism_L2_sum_finrank_eq_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}
namespace Formalism.L2
theorem _root_.solution (T : NormalizedLocalCompatibility D M) (hstd : HeckeStdTw T.B) : Formalism.MainNotions.N.LocsCoverTw D :=
  fun j w h1 h2 hw => sum_finrank_eq_of T (gens_hypsTw T.B hstd h1 h2 (Or.inl hw)) (T.mx_all j w h1 h2 hw)
end Formalism.L2
