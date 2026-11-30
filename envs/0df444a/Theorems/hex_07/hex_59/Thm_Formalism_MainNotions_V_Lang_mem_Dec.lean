-- Prove2me | Theorems.hex_07.hex_59.Thm_Formalism_MainNotions_V_Lang_mem_Dec
-- name    : Formalism.MainNotions.V.Lang.mem_Dec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:38:36.369886+00:00
-- url     : https://prove2.me/theorems/075961e7-8b23-5fdc-bd98-5f4e26196a93
-- title:
--   Lang: mem Dec
-- statement:
--   The Lang construction uses the mem Dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/ScaledValuations/ValuationApplyLtOneIff.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/ScaledValuations/ValuationApplyLtOneIff.lean#L15-L16

import Definitions.hex_78.hex_31.Def_Formalism_ConjugateSelfDual_Statement
import Definitions.hex_03.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_ScaledValuations_ValuationApplyLtOneIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Lang
open Formalism.ConjugateSelfDual
variable {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]

theorem Formalism.MainNotions.V.Lang.mem_Dec {A : ValuationSubring (Ω)} {σ : G F Ω} :
    σ ∈ Dec (F := F) A ↔ σ • A = A := by sorry
