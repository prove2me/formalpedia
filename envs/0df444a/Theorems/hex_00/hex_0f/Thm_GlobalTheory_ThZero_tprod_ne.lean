-- Prove2me | Theorems.hex_00.hex_0f.Thm_GlobalTheory_ThZero_tprod_ne
-- name    : GlobalTheory.ThZero.tprod_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:34:18.22389+00:00
-- url     : https://prove2.me/theorems/000fb7a5-0f6c-4c64-b1d4-8ef42eb06950
-- title:
--   Th Zero: tprod ne
-- statement:
--   The Th Zero construction uses the tprod ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OddThetaProductSiegelEqZeroIffLattice.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OddThetaProductSiegelEqZeroIffLattice.lean#L49-L56

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_69.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaProductSiegelEqZeroIffLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
open GlobalTheory GlobalTheory.ThZero

theorem GlobalTheory.ThZero.tprod_ne (τ : ℍ) (a b : ℂ) (ha : ∀ n : ℕ, 1 - ee (τ : ℂ) ^ (n + 1) * a ≠ 0)
    (hb : ∀ n : ℕ, 1 - ee (τ : ℂ) ^ (n + 1) * b ≠ 0) :
    ∏' n : ℕ, (1 - ee (τ : ℂ) ^ (n + 1) * a) * (1 - ee (τ : ℂ) ^ (n + 1) * b) ≠ 0 := by sorry
