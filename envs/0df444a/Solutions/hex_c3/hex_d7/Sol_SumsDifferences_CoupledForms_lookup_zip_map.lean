-- Prove2me | solution 1 for SumsDifferences.CoupledForms.lookup_zip_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:28:24.954742+00:00
-- url     : https://prove2.me/submissions/2e93fc0a-1321-4376-b125-74594e683c4d

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution {α : Type*} [DecidableEq α] (L : List α) (g : α → G) {j : α} (hj : j ∈ L) :
    ((L.zip (L.map g)).lookup j).getD 0 = g j := by
  induction L with
  | nil => simp at hj
  | cons x L ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases h : j = x
    · subst h; simp
    · have hj' : j ∈ L := by simpa [h] using hj
      have : (j == x) = false := by simpa using h
      rw [this]; exact ih hj'
end SumsDifferences.CoupledForms
