-- Prove2me | Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
-- name    : Formalism.MainNotions.S.LevR.Ctx.IsEePM.sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:37:54.032305+00:00
-- url     : https://prove2.me/theorems/30e519e9-4252-46d1-972a-6d254babfc65
-- title:
--   Is Ee PM: sub
-- statement:
--   The Is Ee PM construction uses the sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/WeightedMirrorLevelOperator.lean#L455-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/WeightedMirrorLevelOperator.lean#L455-L459

import Definitions.hex_da.hex_f1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliarySlotStates
import Definitions.hex_93.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedMirrorLevelOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
set_option linter.unusedVariables false
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LevR
open Formalism.QuantumDeterminants
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
open Formalism.MainNotions.S.LevR.Ctx
variable {B : Base E} {r : ℕ} {C : Ctx B r} {SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E} {b : Bool}

theorem Formalism.MainNotions.S.LevR.Ctx.IsEePM.sub {n : ℕ} {M N : C.FM n} (h : IsEePM C SS b n M) (h' : IsEePM C SS b n N) :
    IsEePM C SS b n (M - N) := by sorry
