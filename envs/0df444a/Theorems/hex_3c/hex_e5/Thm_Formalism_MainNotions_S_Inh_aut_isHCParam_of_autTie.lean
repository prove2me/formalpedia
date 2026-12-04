-- Prove2me | Theorems.hex_3c.hex_e5.Thm_Formalism_MainNotions_S_Inh_aut_isHCParam_of_autTie
-- name    : Formalism.MainNotions.S.Inh.aut_isHCParam_of_autTie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:11:30.955455+00:00
-- url     : https://prove2.me/theorems/3ce5370e-acdc-53cb-a11f-d515df9266a1
-- title:
--   Inh: aut is HCParam of aut Tie
-- statement:
--   The Inh construction uses the aut is HCParam of aut Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/UnitaryPointsRankZeroSubsingleton.lean#L92-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/UnitaryPointsRankZeroSubsingleton.lean#L92-L100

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

theorem Formalism.MainNotions.S.Inh.aut_isHCParam_of_autTie {D : D7} {X : RowsAut} {pl : InfinitePlace X.I.F ≃ D.what₂.Tau}
    (T : AutTie D X pl) (v : InfinitePlace X.I.F) : Formalism.QuantumDeterminants.IsHCParam (X.lam v) := by sorry
