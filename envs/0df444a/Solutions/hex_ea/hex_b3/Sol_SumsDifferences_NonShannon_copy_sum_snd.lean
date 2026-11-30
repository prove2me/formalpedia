-- Prove2me | solution 1 for SumsDifferences.NonShannon.copy_sum_snd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:41:19.919632+00:00
-- url     : https://prove2.me/submissions/8c2feeaa-1850-434d-a67f-2f492cb8c6e7

module
public import Mathlib
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Theorems.hex_74.hex_b6.Thm_SumsDifferences_NonShannon_mem_copySet
public import Theorems.hex_23.hex_8f.Thm_SumsDifferences_NonShannon_copy_sum_fst

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι κ α β : Type*} [DecidableEq κ]
namespace SumsDifferences.NonShannon
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (K : ι → κ)
    (φ : ι → ℝ) :
    ∑ q ∈ copySet s K, copyW s p K q * φ q.2 = ∑ i ∈ s, p i * φ i := by
  classical
  have hswap : ∑ q ∈ copySet s K, copyW s p K q * φ q.2
      = ∑ q ∈ copySet s K, copyW s p K q * φ q.1 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
    · intro q hq
      rw [mem_copySet] at hq ⊢
      exact ⟨hq.2.1, hq.1, hq.2.2.symm⟩
    · intro q hq
      rw [mem_copySet] at hq ⊢
      exact ⟨hq.2.1, hq.1, hq.2.2.symm⟩
    · intro q _; simp
    · intro q _; simp
    · intro q hq
      rw [mem_copySet] at hq
      simp only [copyW, Prod.fst_swap, Prod.snd_swap, hq.2.2]
      ring
  rw [hswap, copy_sum_fst hp K φ]
end SumsDifferences.NonShannon
