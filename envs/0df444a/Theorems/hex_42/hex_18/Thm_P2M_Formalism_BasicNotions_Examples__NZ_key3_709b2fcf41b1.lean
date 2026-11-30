-- Prove2me | Theorems.hex_42.hex_18.Thm_P2M_Formalism_BasicNotions_Examples__NZ_key3_709b2fcf41b1
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_key3_709b2fcf41b1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:55:23.309258+00:00
-- url     : https://prove2.me/theorems/4218e96c-0afd-5809-b2cd-1748581f19d5
-- title:
--   P2 M Formalism Basic Notions Examples  NZ key3 709b2fcf41b1: P2 M Formalism Basic Notions Examples  NZ key3 709b2fcf41b1
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ key3 709b2fcf41b1 construction uses the P2 M Formalism Basic Notions Examples  NZ key3 709b2fcf41b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFamilyAdmissibleThree.lean#L242-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFamilyAdmissibleThree.lean#L242-L253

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_key3_709b2fcf41b1 (W W' : HSp D) (hW' : 0 < W'.rank) (Φ' : HG D →ₗ[ℂ] HG D) (φ' F : (⊤ : Submodule ℂ (HG D)))
    (h1 : inner ℂ (cj (HG D) (thG D W Φ' φ')) (F : HG D) ≠ 0) :
    ∃ Φ : HG D →ₗ[ℂ] HG D, inner ℂ (cj (HG D) (φ' : HG D)) (thG D W' Φ F) ≠ 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«key3» := P2M_Formalism_BasicNotions_Examples__NZ_key3_709b2fcf41b1
