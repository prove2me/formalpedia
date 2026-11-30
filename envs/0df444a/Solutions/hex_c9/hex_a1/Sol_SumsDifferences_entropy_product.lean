-- Prove2me | solution 1 for SumsDifferences.entropy_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:46:45.308598+00:00
-- url     : https://prove2.me/submissions/67ae5dc2-c659-49fa-b429-6b3f9aa5d064

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι ν α β γ : Type*}
namespace SumsDifferences
theorem _root_.solution {S : Finset α} {T : Finset β} {a : α → ℝ} {b : β → ℝ}
    (ha : ∀ x ∈ S, 0 ≤ a x) (hb : ∀ y ∈ T, 0 ≤ b y) (hasum : ∑ x ∈ S, a x = 1)
    (hbsum : ∑ y ∈ T, b y = 1) :
    entropy (S ×ˢ T) (fun z => a z.1 * b z.2) = entropy S a + entropy T b := by
  classical
  have key : ∀ z ∈ S ×ˢ T, Real.negMulLog (a z.1 * b z.2)
      = b z.2 * Real.negMulLog (a z.1) + a z.1 * Real.negMulLog (b z.2) := by
    intro z hz
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hz
    rcases eq_or_lt_of_le (ha _ h1) with h | hA
    · simp [Real.negMulLog, ← h]
    · rcases eq_or_lt_of_le (hb _ h2) with h' | hB
      · simp [Real.negMulLog, ← h']
      · simp only [Real.negMulLog, Real.log_mul (ne_of_gt hA) (ne_of_gt hB)]
        ring
  simp only [entropy]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
  have e1 : ∑ x ∈ S, ∑ y ∈ T, b y * Real.negMulLog (a x) = ∑ x ∈ S, Real.negMulLog (a x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, hbsum, one_mul]
  have e2 : ∑ x ∈ S, ∑ y ∈ T, a x * Real.negMulLog (b y) = ∑ y ∈ T, Real.negMulLog (b y) := by
    rw [Finset.sum_congr rfl (fun x _ => by rw [← Finset.mul_sum])]
    rw [← Finset.sum_mul, hasum, one_mul]
  rw [e1, e2]
end SumsDifferences
