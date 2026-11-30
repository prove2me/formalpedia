-- Prove2me | Theorems.hex_06.hex_17.Thm_GlobalTheory_MeanDual_detNorm_invT_pos_iff
-- name    : GlobalTheory.MeanDual.detNorm_invT_pos_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T10:34:00.340813+00:00
-- url     : https://prove2.me/theorems/0617a42e-ef9c-470a-86bc-bd2b0485e504
-- title:
--   Mean Dual: det Norm inv T pos iff
-- statement:
--   The Mean Dual construction uses the det Norm inv T pos iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetDetNormPos.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetDetNormPos.lean#L57-L60

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.MeanDual
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
variable (E : Type) [Field E] [NumberField E] (j : ℕ)

theorem GlobalTheory.MeanDual.detNorm_invT_pos_iff (g : MatInf E j) :
    0 < detNorm E j (invT E j g) ↔ 0 < detNorm E j g := by sorry
