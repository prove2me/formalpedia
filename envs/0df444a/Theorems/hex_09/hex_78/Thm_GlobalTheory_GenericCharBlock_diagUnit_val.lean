-- Prove2me | Theorems.hex_09.hex_78.Thm_GlobalTheory_GenericCharBlock_diagUnit_val
-- name    : GlobalTheory.GenericCharBlock.diagUnit_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:52:45.143931+00:00
-- url     : https://prove2.me/theorems/0978d929-b23c-4095-ad23-2ed4d747479c
-- title:
--   Generic Char Block: diag Unit val
-- statement:
--   The Generic Char Block construction uses the diag Unit val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockUpperOfGenericCharacter.lean#L48-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockUpperOfGenericCharacter.lean#L48-L48

import Mathlib
import Definitions.hex_b4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperOfGenericCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.GenericCharBlock
open Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.GenericCharBlock.diagUnit_val (f : ι → K) (hf : ∀ a, f a ≠ 0) : (diagUnit f hf).val = diagonal f := by sorry
