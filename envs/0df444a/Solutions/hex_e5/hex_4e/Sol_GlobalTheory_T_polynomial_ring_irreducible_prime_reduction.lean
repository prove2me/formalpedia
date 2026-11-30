-- Prove2me | solution 1 for GlobalTheory.T.polynomial_ring_irreducible_prime_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:03:44.483291+00:00
-- url     : https://prove2.me/submissions/4cae2700-b24f-415f-94fa-380458ad5ef8

import Mathlib
import Definitions.hex_49.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormGramSize
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_0b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialRingIrreduciblePrimeReduction
import Theorems.hex_15.hex_03.Thm_GlobalTheory_TrBasisQuot_trBasis_mod_irreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (d : ℕ) (u : Fin d → F), AlgebraicIndependent k u → ∀ (A : Subalgebra k F), A = Algebra.adjoin k (Set.range u) → ∀ t : A, Irreducible t → Prime t ∧ ∃ m : ℕ, d = m + 1 ∧ ∃ y : Fin m → A, IsTranscendenceBasis k (fun j => Ideal.Quotient.mk (Ideal.span {t}) (y j)) := by
  first | (exact @GlobalTheory.TrBasisQuot.trBasis_mod_irreducible) | (exact GlobalTheory.TrBasisQuot.trBasis_mod_irreducible) | (intros; apply GlobalTheory.TrBasisQuot.trBasis_mod_irreducible  <;> assumption)
end _root_.GlobalTheory.T
