-- Prove2me | solution 1 for GlobalTheory.SignedHC.exGrid_word
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:18:18.501048+00:00
-- url     : https://prove2.me/submissions/3e98e5de-2a2d-4cb8-ace5-8c683f2e6bde

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Theorems.hex_48.hex_f5.Thm_GlobalTheory_SignedHC_word_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
namespace GlobalTheory.SignedHC
theorem _root_.solution : word exGrid.lam exGrid.parD0 =
    [.plus, .minus, .plus, .circPlus, .plus, .circPlus, .plus, .circPlus, .plus, .circPlus, .circMinus] := by
  rw [word_eq (L := [53 / 2, 37 / 2, 21 / 2, 2, 3 / 2, 1, 1 / 2, 0, -1 / 2, -1, -7]) (by decide +kernel)
    (by decide +kernel)]
  decide +kernel
end GlobalTheory.SignedHC
