-- Prove2me | solution 1 for SumsDifferences.MultiScale.card_nsmul_sub_nsmul_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:14.987004+00:00
-- url     : https://prove2.me/submissions/6b9c605a-9706-4941-8856-95ffe5831ab5

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore

set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.MultiScale
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
namespace SumsDifferences.MultiScale
theorem _root_.solution {B : Finset G} (hB : B.Nonempty) {m n m' n' : ℕ}
    (hm : m ≤ m') (hn : n ≤ n') : #(m • B - n • B) ≤ #(m' • B - n' • B) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e : (m + p) • B - (n + q) • B = (m • B - n • B) + (p • B - q • B) := by
    rw [add_nsmul, add_nsmul, sub_add_sub_comm]
  rw [e]
  exact card_le_card_add_right (hB.nsmul.sub hB.nsmul)
end SumsDifferences.MultiScale
