-- Prove2me | Theorems.hex_17.hex_c3.Thm_P2M_Formalism_BasicNotions_Examples__NZ_rankY_pos_aba38cdd2668
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_rankY_pos_aba38cdd2668
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:57:18.04978+00:00
-- url     : https://prove2.me/theorems/17c308f6-cb5b-5c3a-b1ce-2dc35c1665d0
-- title:
--   P2 M Formalism Basic Notions Examples  NZ rank Y pos aba38cdd2668: P2 M Formalism Basic Notions Examples  NZ rank Y pos aba38cdd2668
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ rank Y pos aba38cdd2668 construction uses the P2 M Formalism Basic Notions Examples  NZ rank Y pos aba38cdd2668 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFamilyAdmissibleThree.lean#L157-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFamilyAdmissibleThree.lean#L157-L161

import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_15.hex_e6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFamilyAdmissibleThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.Inhab NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Classical.propDecidable
variable (D : D7)

theorem P2M_Formalism_BasicNotions_Examples__NZ_rankY_pos_aba38cdd2668 (t j : ℕ) (hj : j ≤ D.R.m) : 0 < ((tow D t).Ys j).rank := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«rankY_pos» := P2M_Formalism_BasicNotions_Examples__NZ_rankY_pos_aba38cdd2668
