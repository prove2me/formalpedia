-- Prove2me | Theorems.hex_1f.hex_87.Thm_GlobalTheory_BranchTop_block_tri
-- name    : GlobalTheory.BranchTop.block_tri
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:30:13.939731+00:00
-- url     : https://prove2.me/theorems/1f879eec-5196-4ab0-9111-f8ff445d6c2a
-- title:
--   Branch Top: block tri
-- statement:
--   The Branch Top construction uses the block tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L67-L68

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCommutatorActionInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BranchTop
open Formalism.BasicNotions.TH
variable {R S : ℕ}
variable (r₀ : Fin R) (s₀ : Fin S)

theorem GlobalTheory.BranchTop.block_tri : ∀ a b, sameBlock a b → lowP r₀ s₀ a b ∨ raiseP r₀ s₀ a b ∨ leviP r₀ s₀ a b := by sorry
