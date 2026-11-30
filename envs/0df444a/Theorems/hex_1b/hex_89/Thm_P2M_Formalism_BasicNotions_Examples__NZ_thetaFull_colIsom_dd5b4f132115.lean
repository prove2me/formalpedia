-- Prove2me | Theorems.hex_1b.hex_89.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thetaFull_colIsom_dd5b4f132115
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_thetaFull_colIsom_dd5b4f132115
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:55:26.750054+00:00
-- url     : https://prove2.me/theorems/1b89b708-7116-42a8-852b-57f7cfbe4cde
-- title:
--   P2 M Formalism Basic Notions Examples  NZ theta Full col Isom dd5b4f132115: P2 M Formalism Basic Notions Examples  NZ theta Full col Isom dd5b4f132115
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ theta Full col Isom dd5b4f132115 construction uses the P2 M Formalism Basic Notions Examples  NZ theta Full col Isom dd5b4f132115 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFullColIsom.lean#L188-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFullColIsom.lean#L188-L190

import Definitions.hex_7a.hex_a1.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraTheta
import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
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

theorem P2M_Formalism_BasicNotions_Examples__NZ_thetaFull_colIsom_dd5b4f132115 (u μ j) (x y : D.what₂.Mu u) :
    (thetaFull D).pet _ (((thetaFull D).colAF u μ j x : (thetaFull D).cusp _) : (thetaFull D).AF _)
      ((thetaFull D).colAF u μ j y) = inner ℂ x y := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«thetaFull_colIsom» := P2M_Formalism_BasicNotions_Examples__NZ_thetaFull_colIsom_dd5b4f132115
