-- Prove2me | Theorems.hex_02.hex_94.Thm_GlobalTheory_LKLoc_frobR_mem_intR
-- name    : GlobalTheory.LKLoc.frobR_mem_intR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:25:05.909947+00:00
-- url     : https://prove2.me/theorems/02940535-bb9a-58c4-97e4-a44e19f352fa
-- title:
--   LKLoc: frob R mem int R
-- statement:
--   The LKLoc construction uses the frob R mem int R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPreservesIntegerRing.lean#L6-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPreservesIntegerRing.lean#L6-L13

import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_0b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPreservesIntegerRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKLoc
open GlobalTheory GlobalTheory.LKLoc

theorem GlobalTheory.LKLoc.frobR_mem_intR (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ) :
    ∀ x ∈ intR p K r, frobR p K r x ∈ intR p K r := by sorry
