-- Prove2me | Theorems.hex_03.hex_53.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_ChowDegreeGeoNum_proof_dbf4365c68b8
-- name    : P2M_GroundTheory_Heights__Heights_ObjectsChow_ChowDegreeGeoNum_proof_dbf4365c68b8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:57:02.197677+00:00
-- url     : https://prove2.me/theorems/03533f78-e6b2-5ef6-9cef-fc4c8868a51b
-- title:
--   P2 M Ground Theory Heights  Heights Objects Chow Chow Degree Geo Num proof dbf4365c68b8: P2 M Ground Theory Heights  Heights Objects Chow Chow Degree Geo Num proof dbf4365c68b8
-- statement:
--   The P2 M Ground Theory Heights  Heights Objects Chow Chow Degree Geo Num proof dbf4365c68b8 construction uses the P2 M Ground Theory Heights  Heights Objects Chow Chow Degree Geo Num proof dbf4365c68b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChowDegreeGeoNum.lean#L58-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChowDegreeGeoNum.lean#L58-L106

import Mathlib
import Definitions.hex_7f.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeSection
import Definitions.hex_67.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeClosedPoint
import Definitions.hex_18.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsReductionModP
import Definitions.hex_5c.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
import Definitions.hex_12.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsPointLengthModP
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_b8.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChowDegreeGeoNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime geoNum divSupp multAt)

theorem P2M_GroundTheory_Heights__Heights_ObjectsChow_ChowDegreeGeoNum_proof_dbf4365c68b8 (hS : ChowDegreeSection.Statement) (hP : ChowDegreeClosedPoint.Statement)
    (hR : ReductionModP.Statement) (hC : SectionCycleModP.Statement) (hL : PointLengthModP.Statement) :
    ChowDegreeGeoNum.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ObjectsChow».«ChowDegreeGeoNum».«proof» := P2M_GroundTheory_Heights__Heights_ObjectsChow_ChowDegreeGeoNum_proof_dbf4365c68b8
