-- Prove2me | Theorems.hex_39.hex_81.Thm_P2M_Formalism_BasicNotions_Examples__NZ_component_inclusion_b393a49cc74e
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_component_inclusion_b393a49cc74e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:55:11.616478+00:00
-- url     : https://prove2.me/theorems/398144bc-d1de-53e3-98c2-cf41810706bd
-- title:
--   P2 M Formalism Basic Notions Examples  NZ component inclusion b393a49cc74e: P2 M Formalism Basic Notions Examples  NZ component inclusion b393a49cc74e
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ component inclusion b393a49cc74e construction uses the P2 M Formalism Basic Notions Examples  NZ component inclusion b393a49cc74e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFullColIsom.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFullColIsom.lean#L65-L66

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_component_inclusion_b393a49cc74e (μ j) (x : D.what₂.Mult μ j) : rowP D μ j (rowI D μ j x) = x := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«component_inclusion» := P2M_Formalism_BasicNotions_Examples__NZ_component_inclusion_b393a49cc74e
