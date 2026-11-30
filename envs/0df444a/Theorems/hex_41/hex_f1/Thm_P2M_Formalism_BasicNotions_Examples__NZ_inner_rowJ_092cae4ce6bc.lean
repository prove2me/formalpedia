-- Prove2me | Theorems.hex_41.hex_f1.Thm_P2M_Formalism_BasicNotions_Examples__NZ_inner_rowJ_092cae4ce6bc
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_inner_rowJ_092cae4ce6bc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:58:00.2946+00:00
-- url     : https://prove2.me/theorems/41f17906-6872-5d20-9c91-a0d565eb8b20
-- title:
--   P2 M Formalism Basic Notions Examples  NZ inner row J 092cae4ce6bc: P2 M Formalism Basic Notions Examples  NZ inner row J 092cae4ce6bc
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ inner row J 092cae4ce6bc construction uses the P2 M Formalism Basic Notions Examples  NZ inner row J 092cae4ce6bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFamilyAdmissibleThree.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFamilyAdmissibleThree.lean#L42-L47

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_inner_rowJ_092cae4ce6bc (μ j) (x : D.what₂.Mult μ j) (b : HG D) : inner ℂ (rowJ D μ j x) b = inner ℂ x (rowQ D μ j b) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«inner_rowJ» := P2M_Formalism_BasicNotions_Examples__NZ_inner_rowJ_092cae4ce6bc
