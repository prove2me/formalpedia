-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.etaP_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:06:38.754439+00:00
-- url     : https://prove2.me/submissions/37a3dd6d-db82-4430-9038-6f2f32a45de0

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_b7.hex_d2.Thm_Formalism_MainNotions_TwistedPlaces_t_le_eta
import Theorems.hex_25.hex_e4.Thm_Formalism_MainNotions_TwistedPlaces_one_le_eta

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
theorem _root_.solution (P : ParameterChoice' D L) : eta₃ L ≤ 4 * L.etaSz := by
  unfold eta₃; have := t_le_eta L P; have := one_le_eta L P; linarith
end Formalism.MainNotions.TwistedPlaces
