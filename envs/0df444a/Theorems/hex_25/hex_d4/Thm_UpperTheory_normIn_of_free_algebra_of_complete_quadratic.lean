-- Prove2me | Theorems.hex_25.hex_d4.Thm_UpperTheory_normIn_of_free_algebra_of_complete_quadratic
-- name    : UpperTheory.normIn_of_free_algebra_of_complete_quadratic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:23:15.596306+00:00
-- url     : https://prove2.me/theorems/25d4b9cf-d5c4-57dd-8405-aad5fd7195a4
-- title:
--   Upper Theory: norm In of free algebra of complete quadratic
-- statement:
--   The Upper Theory construction uses the norm In of free algebra of complete quadratic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitaryInvolutions/NormInOfFreeAlgebraOfCompleteQuadratic.lean#L88-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitaryInvolutions/NormInOfFreeAlgebraOfCompleteQuadratic.lean#L88-L125

import Definitions.hex_87.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_IsHerm
import Definitions.hex_1d.hex_b2.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_ExistsMulInvolutionEqFixedUnitOfComplete
import Definitions.hex_88.hex_cf.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_NormInOfFreeAlgebraOfCompleteQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open scoped TensorProduct

theorem UpperTheory.normIn_of_free_algebra_of_complete_quadratic :
    ∀ (k R : Type) [CommRing k] [CommRing R] [IsDomain R] [Algebra k R] (c : R ≃ₐ[k] R) (ϖ ω : R),
        UpperTheory.ConvolutionTheory.D.IsGal c 2 → c ϖ = ϖ → ϖ ≠ 0 →
        (∀ f : ℕ → R, (∀ m, ∃ e, f (m + 1) - f m = ϖ ^ m * e) → ∃ L, ∀ m, ∃ e, f m - L = ϖ ^ m * e) →
        (∀ x : R, (∀ m : ℕ, ∃ e, x = ϖ ^ m * e) → x = 0) →
        Finite (R ⧸ Ideal.span {ϖ}) → IsUnit (ω - c ω) →
        ∀ (A : Type) [CommRing A] [Algebra k A] (n : ℕ) (_ : Module.Basis (Fin n) k A) (x : Aˣ), UpperTheory.ConvolutionTheory.D.NormIn c x := by sorry
