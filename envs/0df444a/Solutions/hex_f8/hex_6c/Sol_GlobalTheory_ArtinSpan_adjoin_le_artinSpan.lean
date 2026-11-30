-- Prove2me | solution 1 for GlobalTheory.ArtinSpan.adjoin_le_artinSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:48:44.656678+00:00
-- url     : https://prove2.me/submissions/9da9fd9c-a675-446d-a218-5877aed918f3

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_a8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialReductionModElementary
import Theorems.hex_9e.hex_54.Thm_GlobalTheory_ArtinSpan_exists_monic
import Theorems.hex_21.hex_8b.Thm_GlobalTheory_ArtinSpan_mul_pow_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ArtinSpan
open Polynomial
variable {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q] {N : ℕ}
namespace GlobalTheory.ArtinSpan
theorem _root_.solution (x : Fin N → Q) (hx : ∏ l, (X - C (x l)) = (X : Q[X]) ^ N)
    (j : ℕ) (hj : j ≤ N) :
    ∀ a ∈ Algebra.adjoin R (x '' {l | j ≤ (l : ℕ)}), a ∈ artinSpan R x j := by
  classical
  induction hj using Nat.decreasingInduction with
  | self =>
    intro a ha
    have he : x '' {l | N ≤ (l : ℕ)} = ∅ := by
      rw [Set.image_eq_empty, Set.eq_empty_iff_forall_notMem]
      intro l hl
      exact absurd l.2 (not_lt.2 hl)
    rw [he, Algebra.adjoin_empty, Algebra.mem_bot] at ha
    obtain ⟨r, rfl⟩ := ha
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, by simp, by simp⟩)
  | of_succ j hjN ih =>
    intro a ha
    obtain ⟨g, hg1, hg2, hg3⟩ := exists_monic (R := R) x hx ⟨j, hjN⟩
    have he : x '' {l | j ≤ (l : ℕ)} = x '' {l | j + 1 ≤ (l : ℕ)} ∪ {x ⟨j, hjN⟩} := by
      rw [← Set.image_singleton, ← Set.image_union]
      congr 1
      ext l
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff, Fin.ext_iff]
      omega
    rw [he, Algebra.adjoin_union_eq_adjoin_adjoin, Subalgebra.mem_restrictScalars,
      ← Subalgebra.mem_toSubmodule, ← Submodule.span_range_natDegree_eq_adjoin hg1 hg3] at ha
    have key : ∀ b : Algebra.adjoin R (x '' {l | j + 1 ≤ (l : ℕ)}), b • a ∈ artinSpan R x j := by
      induction ha using Submodule.span_induction with
      | mem a h =>
        intro b
        simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at h
        obtain ⟨k, hk, rfl⟩ := h
        exact mul_pow_mem x ⟨j, hjN⟩ k (by simp only at hg2 ⊢; omega) (ih _ b.2)
      | zero => simp
      | add a c _ _ ha hc => intro b; rw [smul_add]; exact add_mem (ha b) (hc b)
      | smul r a _ ha => intro b; rw [smul_smul]; exact ha _
    simpa using key 1
end GlobalTheory.ArtinSpan
