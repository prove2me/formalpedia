-- Prove2me | Theorems.hex_1b.hex_32.Thm_GlobalTheory_Forms_exists_log_of_bimul_ne_zero
-- name    : GlobalTheory.Forms.exists_log_of_bimul_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:32:03.144133+00:00
-- url     : https://prove2.me/theorems/1b32bb8a-b24c-591e-b409-9d3884070638
-- title:
--   Forms: exists log of bimul ne zero
-- statement:
--   The Forms construction uses the exists log of bimul ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteRootsOfBimul.lean#L287-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteRootsOfBimul.lean#L287-L296

import Mathlib
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {O : Type*} [CommRing O] [StarRing O] {X : Type*} [AddCommGroup X] [Module O X]

theorem GlobalTheory.Forms.exists_log_of_bimul_ne_zero {w : O} (hw : w + star w = 1) [Module.Finite O X]
    [Module.Projective O X] [Module.Free ℤ O] (t : X → X → ℂ) (h₀ : ∀ y x, t y x ≠ 0)
    (h₂ : ∀ y x x', t y (x + x') = t y x * t y x') (hs : ∀ y x, t y x = t x y)
    (hb : ∀ (a : O) y x, t (a • y) x = t y (star a • x)) :
    ∃ T : X →ₗ[ℤ] X →ₗ[ℤ] ℂ, (∀ y x, T y x = T x y) ∧
      (∀ (a : O) y x, T (a • y) x = T y (star a • x)) ∧
      ∀ y x, t y x = Complex.exp (2 * Real.pi * Complex.I * T y x) := by sorry
