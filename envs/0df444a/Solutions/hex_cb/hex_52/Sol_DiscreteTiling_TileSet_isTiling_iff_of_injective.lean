-- Prove2me | solution 1 for DiscreteTiling.TileSet.isTiling_iff_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T06:22:39.704954+00:00
-- url     : https://prove2.me/submissions/6bd9f15c-74f3-43d5-9222-a67ce177d0f6

module
public import Definitions.hex_e5.hex_57.Def_AM_Mathlib_Combinatorics_Tiling_Function_Disjoint
public import Definitions.hex_92.hex_b8.Def_AM_Mathlib_Combinatorics_Tiling_Function_Union
public import Definitions.hex_71.hex_c7.Def_AM_Mathlib_Combinatorics_Tiling_Function_Tiling
public import Theorems.hex_17.hex_50.Thm_DiscreteTiling_TileSet_isTiling_iff
public import Theorems.hex_34.hex_dc.Thm_DiscreteTiling_TileSet_coeSet_disjoint_iff_disjoint_of_injective
public import Theorems.hex_59.hex_91.Thm_DiscreteTiling_TileSet_union_of_mem_eq_iUnion


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open DiscreteTiling
open Function
open scoped Pointwise
variable {G X ιₚ : Type*} [Group G] [MulAction G X]
variable {ps : Protoset G X ιₚ} {ιₜ : Type*}
open DiscreteTiling.TileSet
namespace DiscreteTiling.TileSet
theorem _root_.solution {t : TileSet ps ιₜ} (h : Injective t) :
    t.IsTiling ↔ ((t : Set (PlacedTile ps)).Pairwise fun x y ↦ Disjoint (x : Set X) y) ∧
      (⋃ pt ∈ t, (pt : Set X)) = Set.univ := by
  rw [isTiling_iff, ← TileSet.disjoint_iff, ← coeSet_disjoint_iff_disjoint_of_injective h,
    union_of_mem_eq_iUnion]
end DiscreteTiling.TileSet
