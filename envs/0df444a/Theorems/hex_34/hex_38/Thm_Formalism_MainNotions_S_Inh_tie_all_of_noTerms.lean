-- Prove2me | Theorems.hex_34.hex_38.Thm_Formalism_MainNotions_S_Inh_tie_all_of_noTerms
-- name    : Formalism.MainNotions.S.Inh.tie_all_of_noTerms
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:58:22.768727+00:00
-- url     : https://prove2.me/theorems/3438ad54-3cf6-55ad-a1e5-ce62a13fb755
-- title:
--   Inh: tie all of no Terms
-- statement:
--   The Inh construction uses the tie all of no Terms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TermTiesEmptyOfLargeIndex.lean#L643-L648
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TermTiesEmptyOfLargeIndex.lean#L643-L648

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_00.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleClassGroupCardPos
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.S.Inh.tie_all_of_noTerms (D : D7) (large₂ : SizeData₂ D) (Cw : ℝ) (h : ∀ u u', IsEmpty (D.s.Term u u'))
    (hR : ∀ u, tie_HRows D u) (hRp : ∀ u, tie_HRowsPos D u) (hA : ∀ u u', tie_HAmp D large₂ u u' Cw) :
    ∃ X : TermTie D, (∀ u u', Nonempty (LoopTie D large₂ X u u' Cw)) ∧ Nonempty (Formalism.MainNotions.S.LocalSplitGroups.TermLocs D X) := by sorry
