-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.clean_value_iff_pair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:13:39.820817+00:00
-- url     : https://prove2.me/submissions/ed5a32ee-0bcd-4da8-8508-fb8fd886355a

import Mathlib
set_option autoImplicit false
theorem solution (A B R : Finset ℤ) (hR : R ⊆ A) (p c : ℤ) :
    (∀ c' ∈ (R ×ˢ B).image (fun x => x.1 + x.2), c' % p = c % p → c' = c) ↔
      (∀ x ∈ A ×ˢ B, (x.1 + x.2) % p = c % p →
        x.1 + x.2 ∈ (R ×ˢ B).image (fun x => x.1 + x.2) → x.1 + x.2 = c) := by
  constructor
  · intro h x _ hx hm
    exact h _ hm hx
  · intro h c' hc' hmod
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc'
    have hy' := Finset.mem_product.mp hy
    exact h y (Finset.mem_product.mpr ⟨hR hy'.1, hy'.2⟩) hmod hc'
