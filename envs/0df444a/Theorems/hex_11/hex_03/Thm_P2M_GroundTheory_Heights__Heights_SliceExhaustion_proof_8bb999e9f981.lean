-- Prove2me | Theorems.hex_11.hex_03.Thm_P2M_GroundTheory_Heights__Heights_SliceExhaustion_proof_8bb999e9f981
-- name    : P2M_GroundTheory_Heights__Heights_SliceExhaustion_proof_8bb999e9f981
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:11:50.637756+00:00
-- url     : https://prove2.me/theorems/110326ce-073f-5d63-b81e-ecb67fe08b4b
-- title:
--   P2 M Ground Theory Heights  Heights Slice Exhaustion proof 8bb999e9f981: P2 M Ground Theory Heights  Heights Slice Exhaustion proof 8bb999e9f981
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Exhaustion proof 8bb999e9f981 construction uses the P2 M Ground Theory Heights  Heights Slice Exhaustion proof 8bb999e9f981 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceExhaustion.lean#L32-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceExhaustion.lean#L32-L49

import Mathlib
import Definitions.hex_49.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceExhaustion
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_7b.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceComponents
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_5f.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLelongError
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_30.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceImmersiveGeneral
import Definitions.hex_5f.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceExhaustion
import Theorems.hex_09.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FibreBound_proof_4038dff927b3
import Theorems.hex_e9.hex_30.Thm_P2M_GroundTheory_Heights__Heights_CutOffDominated_proof_e9b099c76968
import Theorems.hex_b9.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FourB_FubiniStudyChartDensity_proof_879e708d5273
import Theorems.hex_48.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_SliceImmersiveGeneral_proof_cdd465da10a1
import Theorems.hex_c5.hex_01.Thm_P2M_GroundTheory_Heights__Heights_PlaneSliceMass_proof_6799f6abdb38
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
import Theorems.hex_b6.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_SliceSectionMass_proof_139e377538c6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Filter Topology Matrix ComplexSets
open scoped ContDiff

theorem P2M_GroundTheory_Heights__Heights_SliceExhaustion_proof_8bb999e9f981 (hI : SliceIdeal.Statement) (hC : SliceComponents.Statement)
    (hM : SliceMassFinite.Statement) (hE : SliceLelongError.Statement) : SliceExhaustion.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceExhaustion».«proof» := P2M_GroundTheory_Heights__Heights_SliceExhaustion_proof_8bb999e9f981
