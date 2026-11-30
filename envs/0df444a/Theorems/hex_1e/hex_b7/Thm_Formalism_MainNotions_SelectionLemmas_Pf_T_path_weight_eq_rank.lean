-- Prove2me | Theorems.hex_1e.hex_b7.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_path_weight_eq_rank
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.path_weight_eq_rank
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:04:52.301865+00:00
-- url     : https://prove2.me/theorems/1eb7853f-f6f9-438b-b370-9c3ce8547af2
-- title:
--   T: path weight eq rank
-- statement:
--   The T construction uses the path weight eq rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ProdFromSelfEqOne.lean#L110-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ProdFromSelfEqOne.lean#L110-L131

import Definitions.hex_07.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DomOfStripDown
import Definitions.hex_48.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ProdFromSelfEqOne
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
variable {N r K : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.path_weight_eq_rank (D : Formalism.BasicNotions.D7) (h3 : admB3 D) (h4 : ColumnFamilyLowerSet D) (h5 : GenericProjectionCriterion D) : PathWeightEqRank := by sorry
