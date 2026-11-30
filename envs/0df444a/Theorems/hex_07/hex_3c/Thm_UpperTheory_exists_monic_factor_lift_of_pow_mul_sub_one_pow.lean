-- Prove2me | Theorems.hex_07.hex_3c.Thm_UpperTheory_exists_monic_factor_lift_of_pow_mul_sub_one_pow
-- name    : UpperTheory.exists_monic_factor_lift_of_pow_mul_sub_one_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:31:22.44894+00:00
-- url     : https://prove2.me/theorems/073ce0e9-7f01-5380-bad7-e28b1c096e29
-- title:
--   Upper Theory: exists monic factor lift of pow mul sub one pow
-- statement:
--   The Upper Theory construction uses the exists monic factor lift of pow mul sub one pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsMonicFactorLiftOfPowMulSubOnePow.lean#L8-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsMonicFactorLiftOfPowMulSubOnePow.lean#L8-L60

import Mathlib
import Definitions.hex_7a.hex_8c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsRootSubsetProductEquationOfHenselianReduct
import Definitions.hex_fc.hex_3d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsMonicFactorOfRootSubsetProductEquation
import Definitions.hex_36.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsMonicFactorLiftOfPowMulSubOnePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial

theorem UpperTheory.exists_monic_factor_lift_of_pow_mul_sub_one_pow :
    ∀ (A : Type) [CommRing A] (I : Ideal A) [HenselianRing A I] (g : A[X]), g.Monic → ∀ n m : ℕ, g.map (Ideal.Quotient.mk I) = X ^ n * (X - 1) ^ m →
      ∃ P Q : A[X], P.Monic ∧ Q.Monic ∧ g = P * Q ∧ P.map (Ideal.Quotient.mk I) = X ^ n ∧ Q.map (Ideal.Quotient.mk I) = (X - 1) ^ m := by sorry
