-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.DepCoords.mir_wI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:17:42.819048+00:00
-- url     : https://prove2.me/submissions/bebc988e-6624-4803-ba6c-efbdb5f3285d

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_dc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanish
import Theorems.hex_c1.hex_5a.Thm_GlobalTheory_SnMass_VolN_DepCoords_mir_val_in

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
theorem _root_.solution (j : Fin (k + 1)) : mir k r (wI k r j) = wI k r j := by
  have hj := j.isLt
  have hw : (wI k r j).val = r + j.val := by rfl
  exact mir_val_in (by omega)
end GlobalTheory.SnMass.VolN.DepCoords
