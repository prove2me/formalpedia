-- Prove2me | solution 3 for Egrs75.RepairDV.badCountQ_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:21.911352+00:00
-- url     : https://prove2.me/submissions/a4b90711-d2cf-40fd-8088-0d8cdcbaf0a4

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold badCountQ; try unfold Nat.digits; try unfold filter; first | rfl | omega | ring | norm_num | simp_all | grind)
