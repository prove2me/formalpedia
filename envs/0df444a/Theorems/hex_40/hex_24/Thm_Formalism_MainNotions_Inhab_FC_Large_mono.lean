-- Prove2me | Theorems.hex_40.hex_24.Thm_Formalism_MainNotions_Inhab_FC_Large_mono
-- name    : Formalism.MainNotions.Inhab.FC.Large.mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:00:06.780892+00:00
-- url     : https://prove2.me/theorems/4024d90e-0b27-59a3-b0bb-8005881a5368
-- title:
--   Large: mono
-- statement:
--   The Large construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExistsLarge.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExistsLarge.lean#L9-L11

import Definitions.hex_fe.hex_13.Def_Formalism_SharpRestriction_InertJacobiLevels_BTopOfGe
import Definitions.hex_d2.hex_60.Def_Formalism_SharpRestriction_InertJacobiLevels_ExistsLarge
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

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
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.Inhab.FC.Large.mono {C : FC} {K K' : TransportedAlt} {CH : ℝ} (h : C.Large K' CH) (hK : K.le K') : C.Large K CH := by sorry
