-- Prove2me | Theorems.hex_33.hex_13.Thm_Formalism_MainNotions_Inhab_LevGapD_shape0
-- name    : Formalism.MainNotions.Inhab.LevGapD.shape0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:46:22.818752+00:00
-- url     : https://prove2.me/theorems/33132691-6b3b-575e-824f-357505f71473
-- title:
--   Lev Gap D: shape0
-- statement:
--   The Lev Gap D construction uses the shape0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraMods.lean#L158-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraMods.lean#L158-L158

import Definitions.hex_77.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_GaugeExists
import Definitions.hex_18.hex_21.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraGatC
import Definitions.hex_5a.hex_89.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraH
import Definitions.hex_91.hex_d4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_WithSeenTauOf
import Definitions.hex_26.hex_5f.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraMods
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
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7}

theorem Formalism.MainNotions.Inhab.LevGapD.shape0 (large₂ : LevGapD D) (S : Shape0 D) : Shape0 large₂.recS := by sorry
