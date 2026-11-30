-- Prove2me | solution 1 for GlobalTheory.SignedHC.GridData.a_eq_succ_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:32:59.337054+00:00
-- url     : https://prove2.me/submissions/6fed7b8c-ac3f-4a7a-acd1-ab68efa431b9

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
open GlobalTheory.SignedHC.GridData
variable (G : GridData)
namespace GlobalTheory.SignedHC.GridData
theorem _root_.solution (i : ℕ) : G.a i = G.a (i + 1) + G.ga := by unfold a; push_cast; ring
end GlobalTheory.SignedHC.GridData
