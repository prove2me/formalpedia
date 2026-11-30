-- Prove2me | solution 1 for SumsDifferences.NonShannon.HS_copy_snd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:22.739927+00:00
-- url     : https://prove2.me/submissions/5a9a839d-581e-46fa-b233-6cc94395b561

module
public import Mathlib
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Theorems.hex_74.hex_b6.Thm_SumsDifferences_NonShannon_mem_copySet
public import Theorems.hex_a7.hex_92.Thm_SumsDifferences_NonShannon_pushEntropy_copy_snd
public import Theorems.hex_d2.hex_21.Thm_SumsDifferences_pushEntropy_congr


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι G : Type*} [DecidableEq G] [Zero G]
namespace SumsDifferences.NonShannon
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (v : Fin 5 → ι → G)
    {S : Finset (Fin 5)} (hS : S ⊆ {0, 1, 4}) :
    HS (copySet s (keyAB v)) (copyW s p (keyAB v)) (copyFam v) S = HS s p v S := by
  unfold HS
  rw [pushEntropy_congr (g := fun q => tup v S q.2), pushEntropy_copy_snd hp (keyAB v) (tup v S)]
  · rfl
  intro q hq
  have hk := (mem_copySet.mp hq).2.2
  simp only [keyAB, Prod.mk.injEq] at hk
  funext j
  simp only [tup, copyFam]
  by_cases hj : j ∈ S
  · have hj' := hS hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
    rcases hj' with rfl | rfl | rfl
    · simp [hj, hk.1]
    · simp [hj, hk.2]
    · simp [hj]
  · simp [hj]
end SumsDifferences.NonShannon
