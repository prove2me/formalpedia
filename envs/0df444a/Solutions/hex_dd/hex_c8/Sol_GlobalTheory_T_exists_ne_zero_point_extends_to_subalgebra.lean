-- Prove2me | solution 1 for GlobalTheory.T.exists_ne_zero_point_extends_to_subalgebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:14:51.454072+00:00
-- url     : https://prove2.me/submissions/80902b7b-e4ea-421c-8364-5e1e44fb786e

import Mathlib
import Definitions.hex_77.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroForallPointExtendSubalgebra
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroForallPointExtendSubalgebraStatement
import Theorems.hex_f5.hex_31.Thm_GlobalTheory_exists_ne_zero_forall_point_extend_subalgebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k A R : Type) [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [CommRing R] [IsDomain R] [Algebra k R] (ξ : A →ₐ[k] R), Function.Injective ξ → ∀ T : Finset R,
 ∃ (a : A) (S : Subalgebra k R) (hξ : ∀ u, ξ u ∈ S), a ≠ 0 ∧ (∀ t ∈ T, t ∈ S) ∧ ∀ φ : A →ₐ[k] k, φ a ≠ 0 → ∃ ψ : S →ₐ[k] k, ∀ u, ψ ⟨ξ u, hξ u⟩ = φ u := by
  first | exact @GlobalTheory.exists_ne_zero_forall_point_extend_subalgebra | exact GlobalTheory.exists_ne_zero_forall_point_extend_subalgebra | (intros; apply GlobalTheory.exists_ne_zero_forall_point_extend_subalgebra <;> assumption)
end _root_.GlobalTheory.T
