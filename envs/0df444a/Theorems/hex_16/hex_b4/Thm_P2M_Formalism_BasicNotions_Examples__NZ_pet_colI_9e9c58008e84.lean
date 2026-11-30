-- Prove2me | Theorems.hex_16.hex_b4.Thm_P2M_Formalism_BasicNotions_Examples__NZ_pet_colI_9e9c58008e84
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_pet_colI_9e9c58008e84
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:37:05.449391+00:00
-- url     : https://prove2.me/theorems/16b42561-0c80-481e-adad-e0b819a1e172
-- title:
--   P2 M Formalism Basic Notions Examples  NZ pet col I 9e9c58008e84: P2 M Formalism Basic Notions Examples  NZ pet col I 9e9c58008e84
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ pet col I 9e9c58008e84 construction uses the P2 M Formalism Basic Notions Examples  NZ pet col I 9e9c58008e84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFullColIsom.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFullColIsom.lean#L74-L77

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_pet_colI_9e9c58008e84 (u) (x y : D.what₂.Mu u) : petH D (colI D u x) (colI D u y) = inner ℂ x y := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«pet_colI» := P2M_Formalism_BasicNotions_Examples__NZ_pet_colI_9e9c58008e84
