-- Prove2me | Theorems.hex_15.hex_5d.Thm_GlobalTheory_LowestTypes_exists_pos_part
-- name    : GlobalTheory.LowestTypes.exists_pos_part
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:55:07.961942+00:00
-- url     : https://prove2.me/theorems/155da03c-d20f-5a01-a0fa-41ab03a6125b
-- title:
--   Lowest Types: exists pos part
-- statement:
--   The Lowest Types construction uses the exists pos part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L217-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L217-L240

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

theorem GlobalTheory.LowestTypes.exists_pos_part {l : List ℚ} (hs : l.Pairwise (· ≥ ·))
    (h : ∀ v ∈ l, 0 ≤ v ∧ ∃ k : ℤ, v = k) :
    ∃ (a : List ℤ) (m : ℕ), (∀ v ∈ a, 0 < v) ∧ a.Pairwise (· ≥ ·) ∧
      l = a.map (fun v : ℤ => (v : ℚ)) ++ List.replicate m 0 := by sorry
