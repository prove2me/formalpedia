-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.clean_out_complete
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:10:41.476549+00:00
-- url     : https://prove2.me/submissions/27a42d29-f29e-4250-a04d-8aed723dc452

import Mathlib
set_option autoImplicit false
theorem solution (cls : Finset (ℤ × ℤ)) (marked : Finset ℤ) (c : ℤ)
    (hclean : ∀ x ∈ cls, x.1 + x.2 ∈ marked → x.1 + x.2 = c) (out : Finset (ℤ × ℤ))
    (hout : out = cls.filter (fun x => x.1 + x.2 ∉ marked)) :
    cls.filter (fun x => x.1 + x.2 ≠ c) ⊆ out ∧ ∀ x ∈ cls, x ∉ out → x.1 + x.2 = c := by
  have key : ∀ x ∈ cls, x.1 + x.2 ≠ c → x ∈ out := by
    intro x hx hne
    rw [hout, Finset.mem_filter]
    exact ⟨hx, fun hm => hne (hclean x hx hm)⟩
  refine ⟨fun x hx => ?_, fun x hx hxo => ?_⟩
  · rw [Finset.mem_filter] at hx
    exact key x hx.1 hx.2
  · by_contra hne
    exact hxo (key x hx hne)
