-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.aut_autInst_nonempty_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:22:09.64673+00:00
-- url     : https://prove2.me/submissions/36a5326c-8770-4a7b-aefc-c6372ccb3ced

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton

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
open MeasureTheory NumberField Matrix Finset IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] unitary_points_rank_zero_subsingleton
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : D7) : ∃ I : AutInst, I.F = D.host.F ∧ I.E = D.host.E := by
  letI := D.host.cmStar
  exact ⟨aut_inst0 D.host.F D.host.E D.sp.cm, rfl, rfl⟩
end Formalism.MainNotions.S.Inh
