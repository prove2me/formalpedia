-- Prove2me | Theorems.hex_31.hex_c9.Thm_Formalism_MainNotions_SelectionLemmas_Pf_late_vectors_distinct_tops
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.late_vectors_distinct_tops
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:49:22.645901+00:00
-- url     : https://prove2.me/theorems/31c95ba9-0b82-4f58-abd3-ddbabb678018
-- title:
--   Pf: late vectors distinct tops
-- statement:
--   The Pf construction uses the late vectors distinct tops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/LateVectorsDistinctTops.lean#L11-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/LateVectorsDistinctTops.lean#L11-L178

import Definitions.hex_af.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNonzeroOfInjectiveTops
import Definitions.hex_5e.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LateVectorsDistinctTops
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace

theorem Formalism.MainNotions.SelectionLemmas.Pf.late_vectors_distinct_tops : LateVectorsDistinctLeadingTerms := by sorry
