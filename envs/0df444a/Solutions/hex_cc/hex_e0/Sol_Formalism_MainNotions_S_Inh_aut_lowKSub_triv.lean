-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.aut_lowKSub_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:43:12.155909+00:00
-- url     : https://prove2.me/submissions/0a99d8ff-314b-47cf-a249-74b4493a837e

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Theorems.hex_39.hex_1e.Thm_Formalism_MainNotions_S_Inh_aut_lowK_allPos
import Theorems.hex_51.hex_43.Thm_Formalism_MainNotions_S_Inh_aut_kType_triv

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
attribute [local instance] aut_compact_allPos
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (n : ℕ) : lowKSub (allPos n) (Formalism.REAL.rhoC (allPos n)) (aut_triv n) = ⊤ := by
  unfold lowKSub
  apply eq_top_iff.mpr
  apply le_sSup
  show IsKTypeOf (allPos n) (aut_triv n) (Formalism.QuantumDeterminants.lowK (allPos n) (Formalism.REAL.rhoC (allPos n))) ⊤
  rw [aut_lowK_allPos]
  exact aut_kType_triv n
end Formalism.MainNotions.S.Inh
