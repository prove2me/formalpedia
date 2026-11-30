-- Prove2me | Theorems.hex_0c.hex_6a.Thm_GlobalTheory_SplitField_mem_span_of_map_mem_span
-- name    : GlobalTheory.SplitField.mem_span_of_map_mem_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:03:45.229794+00:00
-- url     : https://prove2.me/theorems/0c6a3577-6de8-5ab0-a4eb-66541f7000dc
-- title:
--   Split Field: mem span of map mem span
-- statement:
--   The Split Field construction uses the mem span of map mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MapMulVecMemOfMemSpan.lean#L28-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MapMulVecMemOfMemSpan.lean#L28-L56

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_b3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapMulVecMemOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.SplitField

theorem GlobalTheory.SplitField.mem_span_of_map_mem_span {L E ι : Type} [Field L] [Field E] [Fintype ι] (f : L →+* E) (S : Set (ι → L)) (y : ι → L) (h : (f ∘ y) ∈ Submodule.span E ((fun v => f ∘ v) '' S)) : y ∈ Submodule.span L S := by sorry
