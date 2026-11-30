-- Prove2me | Theorems.hex_36.hex_53.Thm_GlobalTheory_LKLoc_mem_intR_iff_norm_le_one
-- name    : GlobalTheory.LKLoc.mem_intR_iff_norm_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:25:27.819704+00:00
-- url     : https://prove2.me/theorems/365367d0-c52d-5791-a75e-a10e0b2b4eed
-- title:
--   LKLoc: mem int R iff norm le one
-- statement:
--   The LKLoc construction uses the mem int R iff norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKintIffIntegralEntries.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKintIffIntegralEntries.lean#L8-L11

import Mathlib
import Definitions.hex_59.hex_d4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtC
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_f0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIffIntegralEntries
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

theorem GlobalTheory.LKLoc.mem_intR_iff_norm_le_one (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ)
    (x : Kn p K r) : x ∈ intR p K r ↔ ‖x‖ ≤ 1 := by sorry
