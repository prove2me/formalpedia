-- Prove2me | solution 1 for SumsDifferences.pushWeight_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:30.804064+00:00
-- url     : https://prove2.me/submissions/21d89b44-7edd-429c-87bc-9cc1ea764def

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι κ α β γ : Type*} [DecidableEq κ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
omit [DecidableEq κ]
namespace SumsDifferences
theorem _root_.solution {s₁ : Finset ι} {s₂ : Finset κ} {p₁ : ι → ℝ} {p₂ : κ → ℝ}
    {f₁ : ι → α} {f₂ : κ → β} (a : α) (b : β) :
    pushWeight (s₁ ×ˢ s₂) (fun z => p₁ z.1 * p₂ z.2) (fun z => (f₁ z.1, f₂ z.2)) (a, b)
      = pushWeight s₁ p₁ f₁ a * pushWeight s₂ p₂ f₂ b := by
  classical
  rw [pushWeight, pushWeight, pushWeight, Finset.sum_mul_sum]
  rw [show (s₁ ×ˢ s₂).filter (fun z => (f₁ z.1, f₂ z.2) = (a, b))
      = (s₁.filter fun i => f₁ i = a) ×ˢ (s₂.filter fun j => f₂ j = b) from ?_]
  · rw [Finset.sum_product]
  · ext z
    simp only [Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
    tauto
end SumsDifferences
