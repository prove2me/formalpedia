-- Prove2me | solution 2 for DiscreteTiling.TileSet.patch_patch_reindex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:40.551952+00:00
-- url     : https://prove2.me/submissions/3384aa43-2296-4d0b-8988-054bfa203bcf

module
public import Definitions.hex_e5.hex_57.Def_AM_Mathlib_Combinatorics_Tiling_Function_Disjoint
public import Definitions.hex_81.hex_cc.Def_AM_Mathlib_Combinatorics_Tiling_TileSetCard
public import Definitions.hex_99.hex_e4.Def_AM_Mathlib_Combinatorics_Tiling_Patch
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open DiscreteTiling
open Function
open scoped Cardinal Pointwise
variable {G X ιₚ ιₜ ιₜ' Eᵤ : Type*} [Group G] [MulAction G X] {ps : Protoset G X ιₚ}
universe u
variable {ιᵤ ιᵤ' : Type u} [EquivLike Eᵤ ιᵤ' ιᵤ]
open DiscreteTiling.TileSet
theorem solution (t : TileSet ps ιₜ) {s₁ s₂ : Set X} (h : s₂ ⊆ s₁) :
    (t.patch s₂).reindex (t.patchPatchEquiv h) = (t.patch s₁).patch s₂ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
