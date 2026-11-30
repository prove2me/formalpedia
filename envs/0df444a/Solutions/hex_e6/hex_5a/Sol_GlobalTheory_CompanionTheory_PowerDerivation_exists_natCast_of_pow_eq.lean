-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PowerDerivation.exists_natCast_of_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:40:16.026258+00:00
-- url     : https://prove2.me/submissions/45e5acf9-c04a-4abe-a1af-3f0b7267a37b

import Mathlib
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultiplicativeDerivationRank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PowerDerivation
open Polynomial
namespace GlobalTheory.CompanionTheory.PowerDerivation
theorem _root_.solution (k : Type) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (μ : k) (h : μ ^ p = μ) : ∃ i < p, μ = (i : k) := by
  classical
  have hone : 1 < p := hp.out.one_lt
  have hP : (X ^ p - X : k[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k hone
  have hdeg : (X ^ p - X : k[X]).natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq k hone
  haveI : ExpChar k p := ExpChar.prime hp.out
  set S : Finset k := (Finset.range p).image (fun i : ℕ => (i : k)) with hS
  have hcard : S.card = p := by
    rw [hS, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact CharP.natCast_injOn_Iio k p (by simpa using ha) (by simpa using hb) hab
  have hsub : S ⊆ (X ^ p - X : k[X]).roots.toFinset := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have hi : ((i : k)) ^ p = i := by
      have := map_natCast (frobenius k p) i
      rwa [frobenius_def] at this
    rw [Multiset.mem_toFinset, mem_roots hP]
    simp [IsRoot, hi]
  have hEq : S = (X ^ p - X : k[X]).roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [hcard]
    calc _ ≤ Multiset.card (X ^ p - X : k[X]).roots := Multiset.toFinset_card_le _
      _ ≤ _ := card_roots' _
      _ = p := hdeg
  have hμ : μ ∈ S := by
    rw [hEq, Multiset.mem_toFinset, mem_roots hP]
    simp [IsRoot, h]
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hμ
  exact ⟨i, Finset.mem_range.1 hi, rfl⟩
end GlobalTheory.CompanionTheory.PowerDerivation
