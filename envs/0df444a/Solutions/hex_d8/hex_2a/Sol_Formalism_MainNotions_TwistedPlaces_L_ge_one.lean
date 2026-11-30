-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.L_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:41:18.368321+00:00
-- url     : https://prove2.me/submissions/526bffe5-61a0-46c1-baf2-345a4bc1fc43

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
variable (L : SizeData₂ D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution : 1 ≤ large₂ L := by
  show 1 ≤ L.sc.x ^ L.sc.eps
  exact Real.one_le_rpow L.sc.one_lt_alt.le L.sc.eps_pos.le
end Formalism.MainNotions.TwistedPlaces
