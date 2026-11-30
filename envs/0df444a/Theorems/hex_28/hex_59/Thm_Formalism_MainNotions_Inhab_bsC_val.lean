-- Prove2me | Theorems.hex_28.hex_59.Thm_Formalism_MainNotions_Inhab_bsC_val
-- name    : Formalism.MainNotions.Inhab.bsC_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:44:04.047279+00:00
-- url     : https://prove2.me/theorems/2859c4a6-2a2d-504c-9361-174d412e9611
-- title:
--   Inhab: bs C val
-- statement:
--   The Inhab construction uses the bs C val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/VVEqEmptyOfNotIsResidueClassZero.lean#L125-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/VVEqEmptyOfNotIsResidueClassZero.lean#L125-L129

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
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
open Formalism.BasicNotions NumberField IsDedekindDomain
variable {N : ℕ} [NeZero N]

theorem Formalism.MainNotions.Inhab.bsC_val (h t : ZMod N) : (bsC h t).val = bsVal N h.val t.val := by sorry
