-- Prove2me | solution 1 for GlobalTheory.SignedHC.plus_union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:16:35.559048+00:00
-- url     : https://prove2.me/submissions/f694baf7-ae58-43b9-9606-ef607db250da

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum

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
theorem _root_.solution (E E' : Finset ℚ) : plus (E ∪ E') = plus E ∪ plus E' := image_union _ _
end GlobalTheory.SignedHC
