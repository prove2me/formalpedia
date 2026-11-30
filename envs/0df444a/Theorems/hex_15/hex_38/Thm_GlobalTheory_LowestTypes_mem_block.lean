-- Prove2me | Theorems.hex_15.hex_38.Thm_GlobalTheory_LowestTypes_mem_block
-- name    : GlobalTheory.LowestTypes.mem_block
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:55:11.677143+00:00
-- url     : https://prove2.me/theorems/1538d45a-dd30-5a4d-93a5-855c5ac30823
-- title:
--   Lowest Types: mem block
-- statement:
--   The Lowest Types construction uses the mem block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L318-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L318-L324

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypes

theorem GlobalTheory.LowestTypes.mem_block {t : ℕ} {v : ℚ} (h : v ∈ block t) :
    -(((t : ℚ) - 1) / 2) ≤ v ∧ v ≤ ((t : ℚ) - 1) / 2 ∧ ∃ k : ℤ, v = ((t : ℚ) + 1) / 2 + k := by sorry
