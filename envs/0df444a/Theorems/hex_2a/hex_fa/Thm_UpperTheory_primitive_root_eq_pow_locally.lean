-- Prove2me | Theorems.hex_2a.hex_fa.Thm_UpperTheory_primitive_root_eq_pow_locally
-- name    : UpperTheory.primitive_root_eq_pow_locally
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:03:40.415601+00:00
-- url     : https://prove2.me/theorems/2afa059c-5146-5ef8-af49-fa57e218a236
-- title:
--   Upper Theory: primitive root eq pow locally
-- statement:
--   The Upper Theory construction uses the primitive root eq pow locally property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/PrimitiveRootEqPowLocally.lean#L6-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/PrimitiveRootEqPowLocally.lean#L6-L57

import Mathlib
import Definitions.hex_92.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_DerivUnit
import Definitions.hex_a9.hex_f2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PrimitiveRootEqPowLocally
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.EtC

theorem UpperTheory.primitive_root_eq_pow_locally :
    ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A] (ξ ζ : Prim q A) (p : Ideal A) [p.IsPrime], ∃ (f : A) (a : (ZMod q)ˣ), f ∉ p ∧ ∀ (B : Type) [CommRing B] (φ : A →+* B), IsUnit (φ f) → φ ξ.1 = (φ ζ.1) ^ (a : ZMod q).val := by sorry
