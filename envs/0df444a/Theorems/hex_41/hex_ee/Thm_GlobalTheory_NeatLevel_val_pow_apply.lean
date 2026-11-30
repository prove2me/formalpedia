-- Prove2me | Theorems.hex_41.hex_ee.Thm_GlobalTheory_NeatLevel_val_pow_apply
-- name    : GlobalTheory.NeatLevel.val_pow_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:56:27.506809+00:00
-- url     : https://prove2.me/theorems/41ee8362-752e-51d8-b91c-6e9e9f8dd4d7
-- title:
--   Neat Level: val pow apply
-- statement:
--   The Neat Level construction uses the val pow apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubMemSmulTopOfNeatLevel.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubMemSmulTopOfNeatLevel.lean#L9-L14

import Mathlib
import Definitions.hex_24.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfFiniteOrderUnipotentModTwoPrimes
import Definitions.hex_e9.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemSmulTopOfNeatLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.NeatLevel
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

theorem GlobalTheory.NeatLevel.val_pow_apply (W : Submodule R M) (S : Module.End R W) (T : Module.End R M)
    (hST : ∀ y : W, ((S y : W) : M) = T y) (k : ℕ) (y : W) :
    (((S ^ k) y : W) : M) = (T ^ k) y := by sorry
