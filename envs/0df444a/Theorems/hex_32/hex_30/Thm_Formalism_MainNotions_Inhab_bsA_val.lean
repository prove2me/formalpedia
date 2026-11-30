-- Prove2me | Theorems.hex_32.hex_30.Thm_Formalism_MainNotions_Inhab_bsA_val
-- name    : Formalism.MainNotions.Inhab.bsA_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:02:50.343144+00:00
-- url     : https://prove2.me/theorems/32309e25-dfd0-59f3-ae7e-f057aff8c49a
-- title:
--   Inhab: bs A val
-- statement:
--   The Inhab construction uses the bs A val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/VVEqEmptyOfNotIsResidueClassZero.lean#L230-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/VVEqEmptyOfNotIsResidueClassZero.lean#L230-L234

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
variable {φ : Formalism.HC.Frame}

theorem Formalism.MainNotions.Inhab.bsA_val (h t : φ.A) : (bsA h t).val = bsVA h t := by sorry
