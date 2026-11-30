-- Prove2me | solution 1 for GlobalTheory.mem_traceDual_localization_iff_forall_regularForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:16:18.10787+00:00
-- url     : https://prove2.me/submissions/726b04f9-5a4a-46d6-8d69-8e420c0dca82

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_8d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTopFormPoleOrderHeightOnePrimeStatement
import Definitions.hex_d7.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureHeightEqOneOfLiesOverStatement
import Definitions.hex_4f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureHeightOneUniformizerRamificationAStatement
import Definitions.hex_8a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemLocalizationIffForallPrimeStatement
import Definitions.hex_fb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTraceDualLocalizationIffForallRegularForm
import Theorems.hex_bd.hex_18.Thm_GlobalTheory_heightOne_eq_span_irreducible
import Theorems.hex_ea.hex_b6.Thm_GlobalTheory_T_exists_uniformizer_ramification_of_height_one
import Theorems.hex_7b.hex_b4.Thm_GlobalTheory_T_height_eq_one_of_liesOver_height_one
import Theorems.hex_be.hex_37.Thm_GlobalTheory_T_regular_topForm_pole_order_height_one_prime
import Theorems.hex_bc.hex_f9.Thm_GlobalTheory_T_trace_mem_localization_iff_forall_prime_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (k F K : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] [FiniteDimensional F K] (d : ℕ) (u : Fin d → F), AlgebraicIndependent k u → ∀ (A : Subalgebra k F) [IsFractionRing A F], A = Algebra.adjoin k (Set.range u) → ∀ (B : Subalgebra k K), B = (integralClosure A K).restrictScalars k → Algebra.Smooth k B → ∀ τ : DR k K →ₗ[K] K, τ (ExteriorAlgebra.ιMulti K d fun j => D k K (algebraMap F K (u j))) = 1 → ∀ (p : Ideal A), p.IsPrime → p.height = 1 → ∀ z : K, (∀ b : B, ∃ r c : A, r ∉ p ∧ (r : F) * Algebra.trace F K (z * b) = c) ↔ ∀ Q : Ideal B, Q.IsPrime → (∀ a : A, ∀ b : B, (b : K) = algebraMap F K a → (b ∈ Q ↔ a ∈ p)) → (∃ r : B, r ∉ Q ∧ ∃ y ∈ omB k K B d, τ y = r * z) := by
  intro k F K _ _ _ _ _ _ _ _ _ d u hu A _ hA B hB hsm τ hτ p hp hh z
  obtain ⟨t, ht, hpt⟩ := heightOne_eq_span_irreducible k F d u hu A hA p hp hh
  have h2 : ∀ Q : Ideal B, Q.IsPrime → (∀ a : A, ∀ b : B, (b : K) = algebraMap F K a → (b ∈ Q ↔ a ∈ p)) → Q.height = 1 :=
    fun Q hQ hov => GlobalTheory.T.height_eq_one_of_liesOver_height_one k F K A B hB p hp hh Q hQ hov
  have h3 := fun Q hQ hov => GlobalTheory.T.exists_uniformizer_ramification_of_height_one k F K d u hu A hA B hB p hp t ht hpt Q hQ (h2 Q hQ hov) hov
  rw [GlobalTheory.T.trace_mem_localization_iff_forall_prime_alt k F K d u hu A hA B hB p hp hh t ht hpt h2 h3 z]
  constructor
  · intro hl Q hQ hov
    obtain ⟨s, e, he, hs, hun, htd⟩ := h3 Q hQ hov
    exact (GlobalTheory.T.regular_topForm_pole_order_height_one_prime k F K d u hu A hA B hB hsm τ hτ Q hQ (h2 Q hQ hov) t s e ht he hs hun htd z).mpr
      (hl Q hQ hov s e he hs hun htd)
  · intro hr Q hQ hov s e he hs hun htd
    exact (GlobalTheory.T.regular_topForm_pole_order_height_one_prime k F K d u hu A hA B hB hsm τ hτ Q hQ (h2 Q hQ hov) t s e ht he hs hun htd z).mp (hr Q hQ hov)
end GlobalTheory
