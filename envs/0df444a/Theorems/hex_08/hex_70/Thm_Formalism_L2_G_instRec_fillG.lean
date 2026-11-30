-- Prove2me | Theorems.hex_08.hex_70.Thm_Formalism_L2_G_instRec_fillG
-- name    : Formalism.L2.G.instRec_fillG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:51:47.468462+00:00
-- url     : https://prove2.me/theorems/08704b5f-0b21-5283-b719-3a97b2af7ccd
-- title:
--   G: inst Rec fill G
-- statement:
--   The G construction uses the inst Rec fill G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/InstRecFillG.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/InstRecFillG.lean#L87-L91

import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_09.hex_86.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_InstRecFillG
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

theorem Formalism.L2.G.instRec_fillG (L : SizeData₂ D) (K : Consts) (Ce : ℝ) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) (t : HH D) :
    fillG (instRec L K Ce) (bL L) j (false, t) = wj D j (D.eTau.symm (tau1P D.R.toFrame t)) - kaJ D j := by sorry
