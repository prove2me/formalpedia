-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.power_sum_convolution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:20:40.233702+00:00
-- url     : https://prove2.me/submissions/9594173c-c489-4610-b1a3-64a02ae7c3a7

import Mathlib

set_option autoImplicit false

theorem solution (A B : Finset ℤ) (p r e : ℕ) (hp : 0 < p) (hr : r < p) :
    ∑ x ∈ (A ×ˢ B).filter (fun x => (x.1 + x.2) % (p : ℤ) = r), (x.1 + x.2) ^ e =
      ∑ u ∈ Finset.range p, ∑ k ∈ Finset.range (e + 1), (e.choose k : ℤ) *
        ((∑ a ∈ A.filter (fun a => a % (p : ℤ) = u), a ^ k) *
          (∑ b ∈ B.filter (fun b => b % (p : ℤ) = ((r : ℤ) - u) % p), b ^ (e - k))) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  -- rewrite RHS inner sum as a sum over the product of fibers
  have hR : ∀ u ∈ Finset.range p,
      (∑ k ∈ Finset.range (e + 1), (e.choose k : ℤ) *
        ((∑ a ∈ A.filter (fun a => a % (p : ℤ) = u), a ^ k) *
          (∑ b ∈ B.filter (fun b => b % (p : ℤ) = ((r : ℤ) - u) % p), b ^ (e - k)))) =
      ∑ x ∈ (A.filter (fun a => a % (p : ℤ) = u)) ×ˢ
          (B.filter (fun b => b % (p : ℤ) = ((r : ℤ) - u) % p)), (x.1 + x.2) ^ e := by
    intro u _
    rw [Finset.sum_product]
    simp_rw [add_pow, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  have key : ∀ u : ℕ, (u : ℤ) < p → ∀ a b : ℤ,
      ((a + b) % (p : ℤ) = r ∧ (a % (p : ℤ)).toNat = u) ↔
        (a % (p : ℤ) = u ∧ b % (p : ℤ) = ((r : ℤ) - u) % p) := by
    intro u hu a b
    have ha0 : 0 ≤ a % (p : ℤ) := Int.emod_nonneg _ hp'.ne'
    have hr' : (r : ℤ) < p := by exact_mod_cast hr
    have hu0 : (0 : ℤ) ≤ u := by positivity
    constructor
    · rintro ⟨hab, htu⟩
      have hau : a % (p : ℤ) = u := by
        have := Int.toNat_of_nonneg ha0; omega
      refine ⟨hau, ?_⟩
      rw [← hab, ← hau, ← Int.sub_emod]
      simp
    · rintro ⟨hau, hbv⟩
      refine ⟨?_, by rw [hau]; simp⟩
      rw [Int.add_emod, hau, hbv]
      have h1 : ((u : ℤ) + ((r : ℤ) - u)) % p = r := by
        simp only [add_sub_cancel]; exact Int.emod_eq_of_lt (by positivity) hr'
      rw [Int.add_emod, Int.emod_eq_of_lt hu0 hu] at h1
      exact h1
  rw [Finset.sum_congr rfl hR]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (s := (A ×ˢ B).filter
      (fun x => (x.1 + x.2) % (p : ℤ) = r)) (t := Finset.range p)
      (g := fun x => (x.1 % (p : ℤ)).toNat)]
  · refine Finset.sum_congr rfl (fun u hu => ?_)
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    have hu' : (u : ℤ) < p := by exact_mod_cast Finset.mem_range.mp hu
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    have := key u hu' a b
    tauto
  · intro x _
    simp only [Finset.mem_range]
    have h1 := Int.emod_lt_of_pos x.1 hp'
    have h0 := Int.emod_nonneg x.1 hp'.ne'
    omega
