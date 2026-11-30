-- Prove2me | Theorems.hex_15.hex_65.Thm_P2M_Formalism_BasicNotions_Examples__NZ_spX_pos_993cec0b8f78
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_spX_pos_993cec0b8f78
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:38.731663+00:00
-- url     : https://prove2.me/theorems/1565bed4-2ee1-5818-a500-446598041f19
-- title:
--   P2 M Formalism Basic Notions Examples  NZ sp X pos 993cec0b8f78: P2 M Formalism Basic Notions Examples  NZ sp X pos 993cec0b8f78
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ sp X pos 993cec0b8f78 construction uses the P2 M Formalism Basic Notions Examples  NZ sp X pos 993cec0b8f78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFamilyAdmissibleThree.lean#L172-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFamilyAdmissibleThree.lean#L172-L174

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_spX_pos_993cec0b8f78 (j : ℕ) (hj : j ≤ D.R.m) : 0 < (D.sp.X j).rank := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«spX_pos» := P2M_Formalism_BasicNotions_Examples__NZ_spX_pos_993cec0b8f78
