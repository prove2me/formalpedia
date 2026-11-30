-- Prove2me | solution 1 for GlobalTheory.SignedHC.HePair.swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:34:13.878568+00:00
-- url     : https://prove2.me/submissions/8043a3ff-b3bd-4590-9c76-ea081a1c78d8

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
namespace HePair
theorem _root_.solution : ∀ {a b : Letter}, HePair a b → HePair a.swap b.swap := by decide
end HePair
end GlobalTheory.SignedHC
