-- Prove2me | Theorems.hex_29.hex_49.Thm_P2M_Formalism_MainNotions_BridgeLemma__E_int_787bbfea6b00
-- name    : P2M_Formalism_MainNotions_BridgeLemma__E_int_787bbfea6b00
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:00:05.220201+00:00
-- url     : https://prove2.me/theorems/294960bf-5e10-5873-99f8-db0beb495198
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  E int 787bbfea6b00: P2 M Formalism Main Notions Bridge Lemma  E int 787bbfea6b00
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  E int 787bbfea6b00 construction uses the P2 M Formalism Main Notions Bridge Lemma  E int 787bbfea6b00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L181-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L181-L186

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)

theorem P2M_Formalism_MainNotions_BridgeLemma__E_int_787bbfea6b00 (z : 𝓞 E) : A.ιE (z : E) ∈ A.O := by sorry

alias «Formalism».«MainNotions».«BridgeLemma».«ιE_int» := P2M_Formalism_MainNotions_BridgeLemma__E_int_787bbfea6b00
