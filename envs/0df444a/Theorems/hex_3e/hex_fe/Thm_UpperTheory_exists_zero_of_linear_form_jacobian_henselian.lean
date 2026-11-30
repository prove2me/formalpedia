-- Prove2me | Theorems.hex_3e.hex_fe.Thm_UpperTheory_exists_zero_of_linear_form_jacobian_henselian
-- name    : UpperTheory.exists_zero_of_linear_form_jacobian_henselian
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:13:56.100585+00:00
-- url     : https://prove2.me/theorems/3efed03c-2686-42bd-8abf-2b65fc66c91d
-- title:
--   Upper Theory: exists zero of linear form jacobian henselian
-- statement:
--   The Upper Theory construction uses the exists zero of linear form jacobian henselian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsZeroOfLinearFormJacobianHenselian.lean#L36-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsZeroOfLinearFormJacobianHenselian.lean#L36-L103

import Mathlib
import Definitions.hex_df.hex_71.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GoodRoot
import Definitions.hex_fa.hex_e6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsCommonZeroOfJacobianIsUnitHenselian
import Definitions.hex_02.hex_75.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsZeroOfLinearFormJacobianHenselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.Et

theorem UpperTheory.exists_zero_of_linear_form_jacobian_henselian :
    ∀ (A E : Type) [CommRing A] [HenselianLocalRing A] [CommRing E] [Algebra A E] (n : ℕ) (Φ : MvPolynomial (Fin n) E) (L : E →ₗ[A] (Fin n → A)),
      (∀ i, L (MvPolynomial.eval 0 Φ) i ∈ maximalIdeal A) →
      (∀ i j, L (MvPolynomial.eval 0 (MvPolynomial.pderiv j Φ)) i - (if i = j then 1 else 0) ∈ maximalIdeal A) →
      ∃ x : Fin n → A, (∀ j, x j ∈ maximalIdeal A) ∧ L (MvPolynomial.eval (fun j => algebraMap A E (x j)) Φ) = 0 := by sorry
