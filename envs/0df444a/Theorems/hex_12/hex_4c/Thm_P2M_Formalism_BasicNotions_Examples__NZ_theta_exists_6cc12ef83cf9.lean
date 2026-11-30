-- Prove2me | Theorems.hex_12.hex_4c.Thm_P2M_Formalism_BasicNotions_Examples__NZ_theta_exists_6cc12ef83cf9
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_theta_exists_6cc12ef83cf9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:57:03.322448+00:00
-- url     : https://prove2.me/theorems/124c84bf-d255-5cde-b4d1-f1888671ad7a
-- title:
--   P2 M Formalism Basic Notions Examples  NZ theta exists 6cc12ef83cf9: P2 M Formalism Basic Notions Examples  NZ theta exists 6cc12ef83cf9
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ theta exists 6cc12ef83cf9 construction uses the P2 M Formalism Basic Notions Examples  NZ theta exists 6cc12ef83cf9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFullColIsom.lean#L192-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFullColIsom.lean#L192-L193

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_theta_exists_6cc12ef83cf9 : ∃ X : ThetaX D, X.TieRowIsom ∧ X.TieIo := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«theta_exists» := P2M_Formalism_BasicNotions_Examples__NZ_theta_exists_6cc12ef83cf9
