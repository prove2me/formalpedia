-- Prove2me | Theorems.hex_2b.hex_7e.Thm_GlobalTheory_HermOpBound_one_le_norm_single
-- name    : GlobalTheory.HermOpBound.one_le_norm_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:00:48.527003+00:00
-- url     : https://prove2.me/theorems/2b7e8d0d-4144-5f32-9994-f06276a5c2d1
-- title:
--   Herm Op Bound: one le norm single
-- statement:
--   The Herm Op Bound construction uses the one le norm single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianBoundedFormMulVecBound.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianBoundedFormMulVecBound.lean#L27-L29

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_89.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
open GlobalTheory GlobalTheory.HermOpBound

theorem GlobalTheory.HermOpBound.one_le_norm_single {n : ℕ} (a : Fin n) : 1 ≤ ‖(Pi.single a (1:ℂ) : Fin n → ℂ)‖ := by sorry
