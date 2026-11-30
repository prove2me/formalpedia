-- Prove2me | Theorems.hex_38.hex_53.Thm_Formalism_MainNotions_Inhab_bsC_add_nsmul
-- name    : Formalism.MainNotions.Inhab.bsC_add_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:54.683129+00:00
-- url     : https://prove2.me/theorems/3853b153-97de-5752-8f1e-0cc1e01ba93a
-- title:
--   Inhab: bs C add nsmul
-- statement:
--   The Inhab construction uses the bs C add nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExistsLatInst.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExistsLatInst.lean#L14-L17

import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_18.hex_21.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraGatC
import Definitions.hex_3d.hex_df.Def_Formalism_SharpRestriction_InertJacobiLevels_ExistsLatInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.BasicNotions.Examples₂
variable {N : ℕ} [NeZero N]

theorem Formalism.MainNotions.Inhab.bsC_add_nsmul (h t : ZMod N) (i : ℕ) : bsC h (t + i • h) = bsC h t := by sorry
