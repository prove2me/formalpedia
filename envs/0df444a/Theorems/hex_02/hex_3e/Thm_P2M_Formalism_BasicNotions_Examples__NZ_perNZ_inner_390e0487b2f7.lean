-- Prove2me | Theorems.hex_02.hex_3e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_perNZ_inner_390e0487b2f7
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_perNZ_inner_390e0487b2f7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:36.879551+00:00
-- url     : https://prove2.me/theorems/023e09b8-9745-5832-b9a8-cce91d6cb7e9
-- title:
--   P2 M Formalism Basic Notions Examples  NZ per NZ inner 390e0487b2f7: P2 M Formalism Basic Notions Examples  NZ per NZ inner 390e0487b2f7
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ per NZ inner 390e0487b2f7 construction uses the P2 M Formalism Basic Notions Examples  NZ per NZ inner 390e0487b2f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFamilyAdmissibleThree.lean#L232-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFamilyAdmissibleThree.lean#L232-L236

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_perNZ_inner_390e0487b2f7 {t j : ℕ} {φ : HG D} {F : (⊤ : Submodule ℂ (HG D))}
    (h : Formalism.MainNotions.CayleySignature.PerNZ (thetaG D) t j φ F) : inner ℂ (cj (HG D) φ) (F : HG D) ≠ 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«perNZ_inner» := P2M_Formalism_BasicNotions_Examples__NZ_perNZ_inner_390e0487b2f7
