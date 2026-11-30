-- Prove2me | solution 1 for SumsDifferences.NonShannon.HS_copy_fst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:09.018039+00:00
-- url     : https://prove2.me/submissions/7ce8bc9e-82f4-41ce-8cc7-67aa96348bb2

module
public import Mathlib
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Theorems.hex_09.hex_f1.Thm_SumsDifferences_NonShannon_pushEntropy_copy_fst


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι G : Type*} [DecidableEq G] [Zero G]
namespace SumsDifferences.NonShannon
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (v : Fin 5 → ι → G)
    {S : Finset (Fin 5)} (h4 : (4 : Fin 5) ∉ S) :
    HS (copySet s (keyAB v)) (copyW s p (keyAB v)) (copyFam v) S = HS s p v S := by
  have e : (fun q : ι × ι => fun j : Fin 5 => if j ∈ S then copyFam v j q else 0)
      = fun q => tup v S q.1 := by
    funext q j
    simp only [tup, copyFam]
    by_cases hj : j ∈ S
    · have : j ≠ 4 := fun h => h4 (h ▸ hj)
      simp [hj, this]
    · simp [hj]
  unfold HS
  rw [e, pushEntropy_copy_fst hp (keyAB v) (tup v S)]
  rfl
end SumsDifferences.NonShannon
