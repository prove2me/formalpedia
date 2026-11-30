-- Prove2me | solution 2 for Auto.aux_nonlastIndex_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:44:24.842127+00:00
-- url     : https://prove2.me/submissions/baa7f15f-a85b-44f9-8ea7-aa07e8af75c7

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (i : Fin (n + 1)) (hi : i ≠ Fin.last n) :
    i.1 < n := by
  by_contra h
  have hge : n ≤ i.1 := Nat.le_of_not_gt h
  have hle : i.1 ≤ n := Nat.le_of_lt_succ i.2
  apply hi
  apply Fin.ext
  simp only [Fin.val_last]
  omega
end Auto
