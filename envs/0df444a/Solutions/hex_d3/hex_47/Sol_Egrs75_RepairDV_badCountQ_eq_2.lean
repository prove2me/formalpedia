-- Prove2me | solution 2 for Egrs75.RepairDV.badCountQ_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:38:26.554008+00:00
-- url     : https://prove2.me/submissions/b7766ae4-b4fe-4cf7-aa98-82604a96eafd

module
public import Definitions.hex_a1.hex_b7.Def_LeanPool_Egrs75_LeafInduction
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Digits.Lemmas
public import Definitions.hex_7d.hex_90.Def_LeanPool_Egrs75_DigitVector
set_option autoImplicit true
@[expose] public section
public section
open Egrs75 Egrs75.RepairDV
open Nat
open Egrs75
open Egrs75.LeafInduction
theorem solution (q n : ℕ) :
    badCountQ q n = ((Nat.digits q n).filter (fun d => bigQ q d)).length := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
