-- Prove2me | solution 1 for UnitaryProducts.Paper.UnitStepsProse.pow_sub_pow_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:05:21.437761+00:00
-- url     : https://prove2.me/submissions/9bde0816-96c1-4686-9ec8-ebc19701fd94

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
namespace UnitaryProducts.Paper.UnitStepsProse
theorem _root_.solution {A : Type*} [Ring A] (a b : A) (n : ℕ) :
    a ^ n - b ^ n = ∑ k ∈ Finset.range n, a ^ k * (a - b) * b ^ (n - 1 - k) := by
  have he : ∀ k ∈ Finset.range n,
      a ^ k * (a - b) * b ^ (n - 1 - k) =
        a ^ (k + 1) * b ^ (n - (k + 1)) - a ^ k * b ^ (n - k) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have h₁ : n - 1 - k = n - (k + 1) := by omega
    have h₂ : n - k = (n - (k + 1)) + 1 := by omega
    rw [h₁, h₂, pow_succ a, pow_succ' b]
    noncomm_ring
  rw [Finset.sum_congr rfl he,
    Finset.sum_range_sub (fun k ↦ a ^ k * b ^ (n - k))]
  simp
end UnitaryProducts.Paper.UnitStepsProse
