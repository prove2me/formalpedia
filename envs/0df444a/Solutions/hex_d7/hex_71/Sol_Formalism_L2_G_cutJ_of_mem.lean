-- Prove2me | solution 1 for Formalism.L2.G.cutJ_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:58:36.410408+00:00
-- url     : https://prove2.me/submissions/39859393-ab54-4ede-810c-0055b2ffe6c7

import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_09.hex_86.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_InstRecFillG
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G Formalism.MainNotions.Inhab
variable {D : D7}
namespace Formalism.L2.G
theorem _root_.solution {j : ℕ} (hj : j ∈ SizeData₂.lifts D) : cutJ D j = j := by
  have := Finset.mem_Icc.1 hj
  unfold cutJ
  omega
end Formalism.L2.G
