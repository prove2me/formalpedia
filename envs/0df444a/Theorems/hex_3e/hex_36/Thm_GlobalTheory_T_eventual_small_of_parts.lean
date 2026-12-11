-- Prove2me | Theorems.hex_3e.hex_36.Thm_GlobalTheory_T_eventual_small_of_parts
-- name    : GlobalTheory.T.eventual_small_of_parts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T16:16:47.835136+00:00
-- url     : https://prove2.me/theorems/3e3600d8-c926-592a-bf59-6c04194b68fa
-- title:
--   T: eventual small of parts
-- statement:
--   The T construction uses the eventual small of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventualSmallOfPartsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventualSmallOfPartsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualSmallOfParts
import Definitions.hex_55.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseRankDimension
import Definitions.hex_79.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventualSmallOfPartsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Fc GlobalTheory.Fc.Ind
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eventual_small_of_parts : ∀ (𝒜 : FamClass) (σ : RawSel Part 𝒜), AtAll PSeeEx 𝒜 σ → AtAll PPA 𝒜 σ → EvWC (fun _ => True) Small 𝒜 σ := by sorry
