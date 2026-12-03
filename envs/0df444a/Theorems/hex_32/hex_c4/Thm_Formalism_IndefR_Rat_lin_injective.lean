-- Prove2me | Theorems.hex_32.hex_c4.Thm_Formalism_IndefR_Rat_lin_injective
-- name    : Formalism.IndefR.Rat.lin_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:27:54.29546+00:00
-- url     : https://prove2.me/theorems/32c4bc9b-8eea-5dc0-b4da-8c07bb22b69d
-- title:
--   Rat: lin injective
-- statement:
--   The Rat construction uses the lin injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RationalAdjoints/RatThOfLiftTest.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RationalAdjoints/RatThOfLiftTest.lean#L13-L20

import Mathlib
import Definitions.hex_04.hex_14.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatMuOfRowTest
import Definitions.hex_9d.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatThOfLiftTest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Rat
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Cx.CxData

theorem Formalism.IndefR.Rat.lin_injective {E : Type} [AddCommGroup E] [Module ℂ E] {n : ℕ} (v : Fin n → E) (hv : LinearIndependent ℂ v) :
    Function.Injective (lin v) := by sorry
