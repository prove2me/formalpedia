-- Prove2me | solution 1 for Erdos274.Step4Closure.sum_le_sOrd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:32.975804+00:00
-- url     : https://prove2.me/submissions/7e82264a-2ad5-48e1-b550-4e589d419173

module
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
public import Theorems.hex_52.hex_e7.Thm_Erdos274_PrimeOrder_sOrd_def


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Closure
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight SevenJoin PrimeOrder
open scoped ENNReal NNReal
universe u v
namespace Erdos274.Step4Closure
theorem _root_.solution {p : ℕ} {Q : Finset ℕ} (hQ : ∀ x ∈ Q, x.Prime ∧ x < p) :
    ∑ x ∈ Q, ((x : ℝ) ^ ordMod p x)⁻¹ ≤ (sOrd p : ℝ) := by
  have hsub : Q ⊆ p.primesBelow := fun x hx ↦
    Nat.mem_primesBelow.mpr ⟨(hQ x hx).2, (hQ x hx).1⟩
  rw [sOrd_def]
  push_cast
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
end Erdos274.Step4Closure
