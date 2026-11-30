-- Prove2me | solution 1 for SumsDifferences.NonShannon.HS_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:57.198714+00:00
-- url     : https://prove2.me/submissions/6439ca93-5a7f-4c30-9b0d-b36a31b36984

module
public import Mathlib
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Theorems.hex_3c.hex_82.Thm_SumsDifferences_NonShannon_restr_tup
public import Theorems.hex_4d.hex_49.Thm_SumsDifferences_pushEntropy_comp_le


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι G : Type*} [DecidableEq G] [Zero G]
namespace SumsDifferences.NonShannon
theorem _root_.solution {n : ℕ} {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (v : Fin n → ι → G) {S T : Finset (Fin n)} (h : S ⊆ T) : HS s p v S ≤ HS s p v T := by
  have := pushEntropy_comp_le hp (tup v T) (restr S)
  simp only [restr_tup v h] at this
  exact this
end SumsDifferences.NonShannon
