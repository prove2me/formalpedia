-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.exp_injOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:23:28.105424+00:00
-- url     : https://prove2.me/submissions/d5ea1d2b-2f1c-4caa-af19-7d441bad3647

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Theorems.hex_ce.hex_d6.Thm_Formalism_MainNotions_BridgeCSB_Fil_of_exp
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution {X Y : Mat k r} (hX : Fil 1 X) (hY : Fil 1 Y) (h : NormedSpace.exp X = NormedSpace.exp Y) :
    X = Y := by
  have : Fil (2 * r + 1) (X - Y) := Fil.of_exp hX hY (by rw [h, sub_self]; exact Fil.zero _)
  exact sub_eq_zero.1 (this.eq_zero le_rfl)
end Formalism.MainNotions.BridgeCSB
