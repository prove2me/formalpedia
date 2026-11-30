-- Prove2me | Theorems.hex_27.hex_1d.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_of_eq
-- name    : Formalism.MainNotions.S.LevR.Ctx.IsEePM.of_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:38:09.338585+00:00
-- url     : https://prove2.me/theorems/271dcf2c-1215-5e8a-b671-81da35043773
-- title:
--   Is Ee PM: of eq
-- statement:
--   The Is Ee PM construction uses the of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/WeightedMirrorLevelOperator.lean#L521-L521
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/WeightedMirrorLevelOperator.lean#L521-L521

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

theorem Formalism.MainNotions.S.LevR.Ctx.IsEePM.of_eq {n : ℕ} {M N : C.FM n} (h : IsEePM C SS b n M) (e : M = N) : IsEePM C SS b n N := by sorry
