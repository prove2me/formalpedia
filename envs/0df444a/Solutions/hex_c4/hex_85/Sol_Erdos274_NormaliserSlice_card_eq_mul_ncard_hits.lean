-- Prove2me | solution 1 for Erdos274.NormaliserSlice.card_eq_mul_ncard_hits
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:08.377644+00:00
-- url     : https://prove2.me/submissions/bb656e7c-12d7-4b03-8e74-f2b739aa401e

module
public import Definitions.hex_ce.hex_58.Def_Erdos274_ExactCovering_Cells
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
public import Theorems.hex_95.hex_84.Thm_Erdos274_NormaliserSlice_card_piece_eq_ite
public import Theorems.hex_46.hex_70.Thm_Erdos274_NormaliserSlice_sum_card_piece

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
open scoped Pointwise
universe u v
open Erdos274.NormaliserSlice
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable [Fintype G] (C : Group.ExactCovering G ι) (N : Subgroup G)
namespace Erdos274.NormaliserSlice
theorem _root_.solution (i : ι) :
    Nat.card (C.parts i) =
      Nat.card (C.parts i ⊓ N : Subgroup G) * {δ : G ⧸ N | (piece C N i δ).Nonempty}.ncard := by
  classical
  have : Fintype (G ⧸ N) := Fintype.ofFinite _
  rw [← sum_card_piece C N i]
  simp_rw [card_piece_eq_ite C N i]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext δ
  simp
end Erdos274.NormaliserSlice
