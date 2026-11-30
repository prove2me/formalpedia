-- Prove2me | solution 1 for Erdos274.NormaliserSlice.card_piece
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:14.396412+00:00
-- url     : https://prove2.me/submissions/360ad03c-eea4-46ea-b7db-19dedcf443da

module
public import Definitions.hex_ce.hex_58.Def_Erdos274_ExactCovering_Cells
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
public import Theorems.hex_69.hex_97.Thm_Erdos274_NormaliserSlice_mem_piece_iff_of_mem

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
theorem _root_.solution {i : ι} {δ : G ⧸ N} (hne : (piece C N i δ).Nonempty) :
    (piece C N i δ).card = Nat.card (C.parts i ⊓ N : Subgroup G) := by
  classical
  obtain ⟨x₀, h₀⟩ := hne
  have hset : piece C N i δ =
      (univ.filter fun y ↦ y ∈ C.parts i ⊓ N).image (x₀ * ·) := by
    ext x
    rw [mem_piece_iff_of_mem C N h₀, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨x₀⁻¹ * x, by simpa using hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [hset, Finset.card_image_of_injective _ (mul_right_injective x₀),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
end Erdos274.NormaliserSlice
