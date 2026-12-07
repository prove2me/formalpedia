-- Prove2me | Theorems.hex_01.hex_3f.Thm_PvsNP_FinitePathMultiplicities_path_sum_determined_by_capped_counts
-- name    : PvsNP.FinitePathMultiplicities.path_sum_determined_by_capped_counts
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T10:17:58.060742+00:00
-- url     : https://prove2.me/theorems/013fd235-b77b-5ecd-a245-435609b2799d
-- title:
--   Capped multiplicities and one common residue determine finite additive path sums
-- statement:
--   Let A be a finite additive commutative monoid with K elements. Take two finite sets of indexed contributions with weights in A. For every a in A, count the indices of weight a in each set. Suppose the two counts agree after truncating at K, and also agree modulo K factorial. Prove that summing the weights over the first set gives the same element of A as summing the weights over the second set. Equal weights at distinct indices are counted separately.
-- source:
--   A finite additive-monoid period argument used to recover weighted path sums from bounded path counting and modular coefficient extraction.

import Mathlib

set_option autoImplicit false

theorem PvsNP.FinitePathMultiplicities.path_sum_determined_by_capped_counts {A ι κ : Type} [Fintype A] [DecidableEq A] [AddCommMonoid A]
    (first : Finset ι) (second : Finset κ) (weight₁ : ι → A) (weight₂ : κ → A)
    (caps : ∀ a, min (first.filter fun i => weight₁ i = a).card (Fintype.card A) =
      min (second.filter fun i => weight₂ i = a).card (Fintype.card A))
    (residues : ∀ a, (first.filter fun i => weight₁ i = a).card % (Nat.factorial (Fintype.card A)) =
      (second.filter fun i => weight₂ i = a).card % (Nat.factorial (Fintype.card A))) :
    ∑ i ∈ first, weight₁ i = ∑ i ∈ second, weight₂ i := by sorry
