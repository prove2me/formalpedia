-- Prove2me | solution 1 for SumsDifferences.NonShannon.pushWeight_copy_fst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:37.350834+00:00
-- url     : https://prove2.me/submissions/f3fe6ced-d220-4131-86a3-7fc728f810c9

module
public import Mathlib
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Theorems.hex_26.hex_ba.Thm_SumsDifferences_NonShannon_pushWeight_eq_sum_ite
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
    [DecidableEq α] (F : ι → α) (a : α) :
    pushWeight (copySet s K) (copyW s p K) (fun q => F q.1) a = pushWeight s p F a := by
  rw [pushWeight_eq_sum_ite, pushWeight_eq_sum_ite]
  exact copy_sum_fst hp K (fun i => if F i = a then 1 else 0)
end SumsDifferences.NonShannon
