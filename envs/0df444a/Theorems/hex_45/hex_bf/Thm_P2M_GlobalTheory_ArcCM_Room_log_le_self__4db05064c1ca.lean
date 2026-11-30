-- Prove2me | Theorems.hex_45.hex_bf.Thm_P2M_GlobalTheory_ArcCM_Room_log_le_self__4db05064c1ca
-- name    : P2M_GlobalTheory_ArcCM_Room_log_le_self__4db05064c1ca
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:32:53.342127+00:00
-- url     : https://prove2.me/theorems/45bf4dfd-9cd7-5ef2-99c7-6b12585b8079
-- title:
--   P2 M Global Theory Arc CM Room log le self  4db05064c1ca: P2 M Global Theory Arc CM Room log le self  4db05064c1ca
-- statement:
--   The P2 M Global Theory Arc CM Room log le self  4db05064c1ca construction uses the P2 M Global Theory Arc CM Room log le self  4db05064c1ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/LogLeSelf.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/LogLeSelf.lean#L32-L32

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_b9.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridgeAlt
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_32.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsBoundedByPowerOfAtLeastTwoInvD4ep0
import Definitions.hex_83.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LogLeSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM GlobalTheory.ArcCM
open GlobalTheory GlobalTheory.ArcCM GlobalTheory.ArcCM.Room

theorem P2M_GlobalTheory_ArcCM_Room_log_le_self__4db05064c1ca {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ x := by sorry

alias «GlobalTheory».«ArcCM».«Room».«log_le_self'» := P2M_GlobalTheory_ArcCM_Room_log_le_self__4db05064c1ca
