-- Prove2me | solution 1 for GlobalTheory.T.differential_relation_local_ring_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:55:57.442195+00:00
-- url     : https://prove2.me/submissions/c9a9dff3-473c-4f9c-8258-c1704f149858

import Mathlib
import Definitions.hex_f7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagModelExistsOfGiven
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_51.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialRelationLocalRingBound
import Theorems.hex_65.hex_94.Thm_GlobalTheory_wedge_D_eq_pow_mul_wedge_D_of_eq_unit_mul_pow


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
theorem _root_.solution : ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (B : Subalgebra k K) (Q : Ideal B), Q.IsPrime → ∀ (s : B) (m : ℕ) (y : Fin m → K) (T : K) (e : ℕ), 1 ≤ e → s ∈ Q → (∀ v : B, ∃ r : B, r ∉ Q ∧ ∃ c : Fin (m + 1) → B, (r : K) • D k K (v : K) = ∑ l, (c l : K) • (Fin.cons (D k K (s : K)) (fun j => D k K (y j)) : Fin (m + 1) → Ω[K⁄k]) l) → (∃ a r : B, a ∉ Q ∧ r ∉ Q ∧ (r : K) * T = a * s ^ e) → ∃ N Dn : B, N ∉ Q ∧ Dn ∉ Q ∧ (Dn : K) • ExteriorAlgebra.ιMulti K (m + 1) (Fin.cons (D k K T) (fun j => D k K (y j)) : Fin (m + 1) → Ω[K⁄k]) = ((N : K) * (s : K) ^ (e - 1)) • ExteriorAlgebra.ιMulti K (m + 1) (Fin.cons (D k K (s : K)) (fun j => D k K (y j)) : Fin (m + 1) → Ω[K⁄k]) := by
  first | (exact @GlobalTheory.wedge_D_eq_pow_mul_wedge_D_of_eq_unit_mul_pow) | (exact GlobalTheory.wedge_D_eq_pow_mul_wedge_D_of_eq_unit_mul_pow) | (intros; apply GlobalTheory.wedge_D_eq_pow_mul_wedge_D_of_eq_unit_mul_pow  <;> assumption)
end _root_.GlobalTheory.T
