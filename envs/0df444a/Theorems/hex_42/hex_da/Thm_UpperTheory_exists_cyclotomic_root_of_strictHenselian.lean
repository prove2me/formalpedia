-- Prove2me | Theorems.hex_42.hex_da.Thm_UpperTheory_exists_cyclotomic_root_of_strictHenselian
-- name    : UpperTheory.exists_cyclotomic_root_of_strictHenselian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:17:48.729131+00:00
-- url     : https://prove2.me/theorems/42da911b-a03e-54b8-890e-263d43940ad9
-- title:
--   Upper Theory: exists cyclotomic root of strict Henselian
-- statement:
--   The Upper Theory construction uses the exists cyclotomic root of strict Henselian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsCyclotomicRootOfStrictHenselian.lean#L5-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsCyclotomicRootOfStrictHenselian.lean#L5-L36

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_41.hex_a6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsCyclotomicRootOfStrictHenselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC

theorem UpperTheory.exists_cyclotomic_root_of_strictHenselian :
    ∀ (q : ℕ) [NeZero q] (O : Type) [CommRing O], SH O → IsUnit (q : O) → ∃ ζ : O, Polynomial.aeval ζ (Polynomial.cyclotomic q ℤ) = 0 := by sorry
