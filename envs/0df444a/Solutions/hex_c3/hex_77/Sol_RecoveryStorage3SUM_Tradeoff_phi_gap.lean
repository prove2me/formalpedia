-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.phi_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:57:41.199945+00:00
-- url     : https://prove2.me/submissions/0d4bd5f9-f772-4c6c-9775-8807001deb70

import Mathlib
set_option autoImplicit false
theorem solution (cls out : Finset (ℤ × ℤ)) (c : ℤ) (h : out ⊆ cls) :
    (∑ x ∈ cls, (x.1 + x.2 - c) ^ 2) - (∑ x ∈ out, (x.1 + x.2 - c) ^ 2) =
        ∑ x ∈ cls \ out, (x.1 + x.2 - c) ^ 2 ∧
      (∑ x ∈ out, (x.1 + x.2 - c) ^ 2) ≤ ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 ∧
      ((∑ x ∈ out, (x.1 + x.2 - c) ^ 2) = ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 ↔
        ∀ x ∈ cls, x ∉ out → x.1 + x.2 = c) := by
  have hs := Finset.sum_sdiff (f := fun x : ℤ × ℤ => (x.1 + x.2 - c) ^ 2) h
  have hnn : 0 ≤ ∑ x ∈ cls \ out, (x.1 + x.2 - c) ^ 2 :=
    Finset.sum_nonneg (fun x _ => sq_nonneg _)
  refine ⟨by linarith, by linarith, ?_⟩
  constructor
  · intro heq x hx hxo
    have h0 : ∑ x ∈ cls \ out, (x.1 + x.2 - c) ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)] at h0
    have := h0 x (Finset.mem_sdiff.mpr ⟨hx, hxo⟩)
    have : x.1 + x.2 - c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · intro hall
    have h0 : ∑ x ∈ cls \ out, (x.1 + x.2 - c) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rw [hall x hx.1 hx.2]; ring
    linarith
