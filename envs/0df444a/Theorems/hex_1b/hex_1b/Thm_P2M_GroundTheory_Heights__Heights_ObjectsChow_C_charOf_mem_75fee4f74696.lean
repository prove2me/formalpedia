-- Prove2me | Theorems.hex_1b.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_C_charOf_mem_75fee4f74696
-- name    : P2M_GroundTheory_Heights__Heights_ObjectsChow_C_charOf_mem_75fee4f74696
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:50.696884+00:00
-- url     : https://prove2.me/theorems/1b1b9871-5637-5ae7-88dc-8558a0bedc5a
-- title:
--   P2 M Ground Theory Heights  Heights Objects Chow C char Of mem 75fee4f74696: P2 M Ground Theory Heights  Heights Objects Chow C char Of mem 75fee4f74696
-- statement:
--   The P2 M Ground Theory Heights  Heights Objects Chow C char Of mem 75fee4f74696 construction uses the P2 M Ground Theory Heights  Heights Objects Chow C char Of mem 75fee4f74696 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PObjectsVertPartEq.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PObjectsVertPartEq.lean#L44-L52

import Mathlib
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_f5.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeGeoNum
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_ac.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PObjectsVertPartEq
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
open MvPolynomial NumberField VerticalPartMultiplicity
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk)

theorem P2M_GroundTheory_Heights__Heights_ObjectsChow_C_charOf_mem_75fee4f74696 {n : ℕ} (W : Ideal (MRing (PBlk n))) :
    (C ((ReciprocityTheory.ChartRestriction.G.Geo.charOf W : ℕ) : ℤ) : MRing (PBlk n)) ∈ W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ObjectsChow».«C_charOf_mem» := P2M_GroundTheory_Heights__Heights_ObjectsChow_C_charOf_mem_75fee4f74696
