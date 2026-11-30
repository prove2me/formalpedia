-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.t_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:40:37.371249+00:00
-- url     : https://prove2.me/submissions/23d71926-01f8-4fdf-8353-2e784e7aac9b

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7}
variable (D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution : (D.R.r : ℝ) + 5 ≤ D.R.t := by
  have h2 := D.R.rank_add_five_le
  have h' : D.R.r + 5 ≤ D.R.t := by
    unfold Formalism.BasicNotions.Ranks.r
    omega
  exact_mod_cast h'
end Formalism.MainNotions.TwistedPlaces
