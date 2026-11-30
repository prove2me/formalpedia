-- Prove2me | solution 1 for GlobalTheory.T.adjoin_inverse_element_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:32:18.13459+00:00
-- url     : https://prove2.me/submissions/0583574c-8a54-492e-814e-d7cf559dc406

import Mathlib
import Definitions.hex_66.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinInverseElementForm
import Mathlib
import Definitions.hex_6b.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinInverseElementFormStatement
import Theorems.hex_cc.hex_4e.Thm_GlobalTheory_CompanionTheory_Ggeo_exists_numerator_of_mem_adjoin_insert_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (T : Type) (Ω : Type) [Field Ω] [CharZero Ω] (u : T → Ω) (f : Ω) (S : Subalgebra ℚ Ω),
    S = Algebra.adjoin ℚ (insert f⁻¹ (Set.range u)) → ∀ F : MvPolynomial T ℚ, aeval u F = f → f ≠ 0 → ∀ s : S,
    ∃ (G : MvPolynomial T ℚ) (k : ℕ), (s : Ω) * f ^ k = aeval u G := by
  first | exact @GlobalTheory.CompanionTheory.Ggeo.exists_numerator_of_mem_adjoin_insert_inv | exact GlobalTheory.CompanionTheory.Ggeo.exists_numerator_of_mem_adjoin_insert_inv | (intros; apply GlobalTheory.CompanionTheory.Ggeo.exists_numerator_of_mem_adjoin_insert_inv <;> assumption)
end _root_.GlobalTheory.T
