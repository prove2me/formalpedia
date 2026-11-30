-- Prove2me | solution 1 for GlobalTheory.T.galAlgClosureRat_primitiveRoot_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:36:07.781902+00:00
-- url     : https://prove2.me/submissions/129c84be-4523-430e-9327-ca421a4a8527

import Mathlib
import Definitions.hex_42.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalAlgClosureRatPrimitiveRootEqPow
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_76.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalAlgClosureRatPrimitiveRootEqPowStatement
import Theorems.hex_eb.hex_d6.Thm_GlobalTheory_algEquiv_primitiveRoot_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (s : Ω ≃ₐ[ℚ] Ω) (q : ℕ), 0 < q → ∃ e : ℤ, IsCoprime e (q : ℤ) ∧ ∀ ζ : Ω, IsPrimitiveRoot ζ q → s ζ = ζ ^ e := by
  first | exact @GlobalTheory.algEquiv_primitiveRoot_pow | exact GlobalTheory.algEquiv_primitiveRoot_pow | (intros; apply GlobalTheory.algEquiv_primitiveRoot_pow <;> assumption)
end _root_.GlobalTheory.T
