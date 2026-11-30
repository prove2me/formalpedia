-- Prove2me | Theorems.hex_3d.hex_de.Thm_GlobalTheory_exists_coord_family_of_finite
-- name    : GlobalTheory.exists_coord_family_of_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:20:22.74887+00:00
-- url     : https://prove2.me/theorems/3ddee424-35d4-47d7-9357-d04c55682e7d
-- title:
--   Global Theory: exists coord family of finite
-- statement:
--   The Global Theory construction uses the exists coord family of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricFormSumOfSquares.lean#L7-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricFormSumOfSquares.lean#L7-L36

import Mathlib
import Definitions.hex_1a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFormSumOfSquares
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open scoped BigOperators

theorem GlobalTheory.exists_coord_family_of_finite (X : Type) [AddCommGroup X] [Module.Finite ℤ X] :
    ∃ (n : ℕ) (e : Fin n → X) (c : Fin n → (X →ₗ[ℤ] ℤ)),
      ∀ (f : X →ₗ[ℤ] ℤ) (x : X), f x = ∑ i, c i x * f (e i) := by sorry
