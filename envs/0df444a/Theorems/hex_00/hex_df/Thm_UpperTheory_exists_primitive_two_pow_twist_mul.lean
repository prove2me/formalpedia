-- Prove2me | Theorems.hex_00.hex_df.Thm_UpperTheory_exists_primitive_two_pow_twist_mul
-- name    : UpperTheory.exists_primitive_two_pow_twist_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:31:23.868651+00:00
-- url     : https://prove2.me/theorems/00df15c0-e4d6-5fbb-b48e-b28003efdd33
-- title:
--   Upper Theory: exists primitive two pow twist mul
-- statement:
--   The Upper Theory construction uses the exists primitive two pow twist mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ExistsPrimitiveTwoPowTwistMul.lean#L3-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ExistsPrimitiveTwoPowTwistMul.lean#L3-L47

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExistsPrimitiveTwoPowTwistMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.exists_primitive_two_pow_twist_mul :
    ∀ (O : Type) [CommRing O] [IsDomain O] (N : ℕ) [NeZero N] (χ : DirichletCharacter O N) (c n : ℕ), χ.conductor = 2 ^ c → c < n → ∀ ξ : DirichletCharacter O (2 ^ n), ξ.IsPrimitive → ∃ ξ₁ : DirichletCharacter O (2 ^ n), ξ₁.IsPrimitive ∧ ∀ a : ℤ, IsCoprime a (2 * N : ℕ) → ξ₁ a = χ a * ξ a := by sorry
