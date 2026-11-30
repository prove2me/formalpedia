-- Prove2me | solution 1 for GlobalTheory.T.fractional_ideal_inverse_bounded_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:31:35.672245+00:00
-- url     : https://prove2.me/submissions/d00d17e8-7215-46a0-9af6-6a549b319cff

import Mathlib
import Definitions.hex_dd.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealInverseBoundedIndex
import Mathlib
import Definitions.hex_8f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealInverseBoundedIndexStatement
import Theorems.hex_82.hex_44.Thm_GlobalTheory_exists_principal_mul_integral_ideal_contains_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A K : Type) [CommRing A] [IsDomain A] [CharZero A] [Module.Finite ℤ A]
    [Field K] [Algebra A K] [IsFractionRing A K],
    ∃ M : ℤ, M ≠ 0 ∧ ∀ I J : Submodule A K, I * J = 1 →
      ∃ x : K, x ≠ 0 ∧ Submodule.span A {x} * I ≤ 1 ∧ (M : K) ∈ Submodule.span A {x} * I := by
  first | exact @GlobalTheory.exists_principal_mul_integral_ideal_contains_int | exact GlobalTheory.exists_principal_mul_integral_ideal_contains_int | (intros; apply GlobalTheory.exists_principal_mul_integral_ideal_contains_int <;> assumption)
end _root_.GlobalTheory.T
