-- Prove2me | solution 1 for SumsDifferences.pushEntropy_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:12.366904+00:00
-- url     : https://prove2.me/submissions/910522f7-bf10-495b-ba74-a4a7660ef79c

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Theorems.hex_6d.hex_b4.Thm_SumsDifferences_pushWeight_congr

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ δ : Type*}
namespace SumsDifferences
theorem _root_.solution [DecidableEq α] {s : Finset ι} {p : ι → ℝ} {f g : ι → α}
    (h : ∀ i ∈ s, f i = g i) : pushEntropy s p f = pushEntropy s p g := by
  classical
  have himg : s.image f = s.image g := by
    ext a
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (h i hi).symm⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, h i hi⟩
  simp only [pushEntropy, himg]
  exact Finset.sum_congr rfl fun a _ => by rw [pushWeight_congr h a]
end SumsDifferences
