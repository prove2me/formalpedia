-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.loop_ties_nonempty_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:22:51.827856+00:00
-- url     : https://prove2.me/submissions/16dcfcdd-3f02-4705-a918-43798d80deae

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
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (Cn : ℝ) :
    Nonempty (Formalism.MainNotions.UniformConstantsAndStatements.Ties D large₂ Cn) ↔ ∃ X : TermTie D, ∀ u u', Nonempty (LoopTie D large₂ X u u' Cn) := by
  constructor
  · rintro ⟨T⟩
    exact ⟨T.X, fun u u' => ⟨T.Y u u'⟩⟩
  · rintro ⟨X, hY⟩
    exact ⟨⟨X, fun u u' => (hY u u').some⟩⟩
end Formalism.MainNotions.S.Inh
