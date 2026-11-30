-- Prove2me | solution 1 for Formalism.MainNotions.chosenThin_of_boxes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:50:17.221134+00:00
-- url     : https://prove2.me/submissions/4774cec3-806c-4ce7-b9c9-43fa237721fa

import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Theorems.hex_e8.hex_5b.Thm_Formalism_MainNotions_chosenThin_of_boxesN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
namespace Formalism.MainNotions
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hL : LitThin) (hB : BoxesF Fm) (hR : QDRowsF Fm)
    (_hQ : ∃ C5 : ℝ, 0 < C5 ∧ ChosenQD Fm C5) : ∃ c6 : ℝ, 0 < c6 ∧ ChosenThin Fm c6 :=
  chosenThin_of_boxesN Fm hL hB hR
end Formalism.MainNotions
