-- Prove2me | Theorems.hex_26.hex_98.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_latest_list_nodup
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.latest_list_nodup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:45:00.649064+00:00
-- url     : https://prove2.me/theorems/26983c1d-71be-5d55-9ace-7c2766d1cdd3
-- title:
--   T: latest list nodup
-- statement:
--   The T construction uses the latest list nodup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CountFromEqFilterLength.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/CountFromEqFilterLength.lean#L50-L51

import Definitions.hex_ab.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DplusLeBeA
import Definitions.hex_98.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypicalPathOrdersSmall
import Definitions.hex_93.hex_5e.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_FinalT
import Definitions.hex_9a.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CountFromEqFilterLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
open Formalism.InvariantFactorPaths

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.latest_list_nodup (P : ℕ → Bool) (M : ℕ) : (latestList P M).Nodup := by sorry
