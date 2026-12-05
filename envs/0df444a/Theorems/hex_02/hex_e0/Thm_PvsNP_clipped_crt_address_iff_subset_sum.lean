-- Prove2me | Theorems.hex_02.hex_e0.Thm_PvsNP_clipped_crt_address_iff_subset_sum
-- name    : PvsNP.clipped_crt_address_iff_subset_sum
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T02:20:55.792215+00:00
-- url     : https://prove2.me/theorems/02e0267d-3f6e-5b23-af44-14cdde8af32f
-- title:
--   Clipped prime-residue addresses encode an exact subset sum
-- statement:
--   Let each selected item contribute a packed integer supported only on its own group of prime residues. Assume the sum of all packed integers lies in one common period and that the discrepancy from the scaled exact sum is nonnegative and less than half one lattice step. Then an address in the prescribed clipped interval realizing a choice of groups exists exactly when an exact target subset sum exists.
-- source:
--   Chinese remainder uniqueness and bounded rounding of binary exact subset-sum instances. Exact knapsack background: Richard Karp, Reducibility Among Combinatorial Problems, https://doi.org/10.1007/978-1-4684-2001-2_9 .

import Mathlib

open scoped BigOperators

theorem PvsNP.clipped_crt_address_iff_subset_sum {ι : Type*} [DecidableEq ι] (items : Finset ι)
    (ps : Finset ℕ) (owner : ℕ → ι) (weight packed : ι → ℕ) (base target cap : ℤ)
    (prime : ∀ p ∈ ps, p.Prime)
    (support : ∀ p ∈ ps, ∀ i, i ≠ owner p → p ∣ packed i)
    (inside : ∑ i ∈ items, packed i < ∏ p ∈ ps, p)
    (local_error : ∀ i ∈ items,
      0 ≤ ((∏ p ∈ ps, p : ℕ) : ℤ) * weight i - base * packed i ∧
      ((∏ p ∈ ps, p : ℕ) : ℤ) * weight i - base * packed i ≤ cap)
    (budget : 2 * (items.card : ℤ) * cap < ((∏ p ∈ ps, p : ℕ) : ℤ))
    (cap_nonneg : 0 ≤ cap) :
    let L := ∏ p ∈ ps, p
    (∃ u : ℕ, u < L ∧ 2 * ((L : ℤ) * target) - L < 2 * (base * u) ∧
      base * u ≤ (L : ℤ) * target ∧
      ∃ chosen ⊆ items, ∀ p ∈ ps,
        u ≡ (if owner p ∈ chosen then packed (owner p) else 0) [MOD p]) ↔
    ∃ chosen ⊆ items, (∑ i ∈ chosen, (weight i : ℤ)) = target := by sorry
