-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.DepCoords.pos_esI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:17:48.099151+00:00
-- url     : https://prove2.me/submissions/40756bbb-20b9-4159-8b08-335d97cb1bb1

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_dc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanish
import Theorems.hex_cf.hex_ad.Thm_GlobalTheory_SnMass_VolN_DepCoords_esI_val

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
open Formalism.QuantumDeterminants GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.DepCoords
variable {k r : ℕ}
namespace GlobalTheory.SnMass.VolN.DepCoords
theorem _root_.solution (a : Fin r) : pos k r (esI k r a) = 2 * r - a.val := by
  have ha := a.isLt
  unfold pos
  rw [esI_val, if_neg (by omega), if_neg (by omega)]
  omega
end GlobalTheory.SnMass.VolN.DepCoords
