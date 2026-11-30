-- Prove2me | Theorems.hex_38.hex_4c.Thm_Formalism_MainNotions_SelectionLemmas_Pf_column_word_reduction_of_four
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.column_word_reduction_of_four
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:48:55.980437+00:00
-- url     : https://prove2.me/theorems/384c2614-b4dc-4f61-98ab-c81a9080f727
-- title:
--   Pf: column word reduction of four
-- statement:
--   The Pf construction uses the column word reduction of four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ColumnWordReductionOfFour.lean#L84-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ColumnWordReductionOfFour.lean#L84-L95

import Definitions.hex_36.hex_25.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SegmentReductionOfColumnWords
import Definitions.hex_c5.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ColumnWordReductionOfFour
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.column_word_reduction_of_four (D : Formalism.BasicNotions.D7) (hB12 : NestedTypeBound D) (C₀ : ℝ) (h1 : FrobeniusReductionProduct C₀) (h2 : ProductAllowedLetters C₀)
    (h3 : ColumnConditionsWithMargin C₀) (h4 : ProductOrdersBounded C₀) : ColumnWordReductionLifts C₀ := by sorry
