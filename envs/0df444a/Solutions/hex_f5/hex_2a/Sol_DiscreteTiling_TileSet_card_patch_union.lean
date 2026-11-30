-- Prove2me | solution 1 for DiscreteTiling.TileSet.card_patch_union
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T06:21:46.002172+00:00
-- url     : https://prove2.me/submissions/aca9f401-c396-4841-95f7-4f53ba30e265

module
public import Definitions.hex_e5.hex_57.Def_AM_Mathlib_Combinatorics_Tiling_Function_Disjoint
public import Definitions.hex_81.hex_cc.Def_AM_Mathlib_Combinatorics_Tiling_TileSetCard
public import Definitions.hex_99.hex_e4.Def_AM_Mathlib_Combinatorics_Tiling_Patch
public import Theorems.hex_e6.hex_8a.Thm_DiscreteTiling_TileSet_card_patch_apply_of_inter_nonempty
public import Theorems.hex_e3.hex_3e.Thm_DiscreteTiling_TileSet_card_patch_apply_of_inter_eq_empty
public import Theorems.hex_cc.hex_b1.Thm_DiscreteTiling_TileSetCard_coe_sup
public import Theorems.hex_06.hex_ad.Thm_DiscreteTiling_TileSetFunction_toVarTileSetFunction_apply
public import Theorems.hex_c1.hex_1e.Thm_DiscreteTiling_TileSetFunction_toVarTileSetFunction_const
public import Theorems.hex_c9.hex_27.Thm_DiscreteTiling_TileSetFunction_toVarTileSetFunction_toTileSetFunction
public import Theorems.hex_6f.hex_55.Thm_DiscreteTiling_TileSet_card_reindex_of_equivLike
public import Theorems.hex_0c.hex_36.Thm_DiscreteTiling_TileSet_coeSet_sigma
public import Theorems.hex_4f.hex_cf.Thm_DiscreteTiling_TileSet_coeSet_sum
public import Theorems.hex_18.hex_71.Thm_DiscreteTiling_TileSet_coe_sigma
public import Theorems.hex_bf.hex_ec.Thm_DiscreteTiling_TileSet_coe_sum
public import Theorems.hex_81.hex_92.Thm_DiscreteTiling_TileSet_finiteDistinctIntersectionsOn_empty
public import Theorems.hex_b4.hex_b4.Thm_DiscreteTiling_TileSet_finiteDistinctIntersectionsOn_of_subsingleton
public import Theorems.hex_8a.hex_89.Thm_DiscreteTiling_TileSet_finiteDistinctIntersectionsOn_univ_iff
public import Theorems.hex_f9.hex_be.Thm_DiscreteTiling_TileSet_mem_sum
public import Theorems.hex_00.hex_c7.Thm_DiscreteTiling_TileSet_smul_prod_one
public import Theorems.hex_31.hex_82.Thm_DiscreteTiling_TileSet_smul_prod_refl
public import Theorems.hex_cb.hex_36.Thm_DiscreteTiling_TileSet_symmetryGroup_of_isEmpty
public import Theorems.hex_47.hex_46.Thm_DiscreteTiling_TileSet_symmetryGroup_reindex
public import Theorems.hex_96.hex_c6.Thm_DiscreteTiling_TileSet_symmetryGroup_reindex_of_bijective
attribute [local simp] DiscreteTiling.TileSet.card_reindex_of_equivLike
attribute [local simp] DiscreteTiling.TileSet.coeSet_sigma
attribute [local simp] DiscreteTiling.TileSet.coeSet_sum
attribute [local simp] DiscreteTiling.TileSet.coe_sigma
attribute [local simp] DiscreteTiling.TileSet.coe_sum
attribute [local simp] DiscreteTiling.TileSet.finiteDistinctIntersectionsOn_empty
attribute [local simp] DiscreteTiling.TileSet.finiteDistinctIntersectionsOn_of_subsingleton
attribute [local simp] DiscreteTiling.TileSet.finiteDistinctIntersectionsOn_univ_iff
attribute [local simp] DiscreteTiling.TileSet.mem_sum
attribute [local simp] DiscreteTiling.TileSet.smul_prod_one
attribute [local simp] DiscreteTiling.TileSet.smul_prod_refl
attribute [local simp] DiscreteTiling.TileSet.symmetryGroup_of_isEmpty
attribute [local simp] DiscreteTiling.TileSet.symmetryGroup_reindex
attribute [local simp] DiscreteTiling.TileSet.symmetryGroup_reindex_of_bijective
attribute [local simp] DiscreteTiling.TileSetFunction.toVarTileSetFunction_apply
attribute [local simp] DiscreteTiling.TileSetFunction.toVarTileSetFunction_const
attribute [local simp] DiscreteTiling.TileSetFunction.toVarTileSetFunction_toTileSetFunction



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
namespace DiscreteTiling.TileSet
theorem _root_.solution (t : TileSet ps ιₜ) (s₁ s₂ : Set X) :
    (t.patch (s₁ ∪ s₂)).card = (t.patch s₁).card ⊔ (t.patch s₂).card := by
  ext pt
  rw [TileSetCard.coe_sup, Pi.sup_apply]
  rcases Set.eq_empty_or_nonempty (s₁ ∩ pt) with h₁ | h₁
  · rw [t.card_patch_apply_of_inter_eq_empty h₁]
    rcases Set.eq_empty_or_nonempty (s₂ ∩ pt) with h₂ | h₂
    · rw [t.card_patch_apply_of_inter_eq_empty h₂]
      have h₁₂ : (s₁ ∪ s₂) ∩ pt = ∅ := by simp [Set.union_inter_distrib_right, h₁, h₂]
      simp [t.card_patch_apply_of_inter_eq_empty h₁₂]
    · rw [t.card_patch_apply_of_inter_nonempty h₂]
      have h₁₂ : ((s₁ ∪ s₂) ∩ pt).Nonempty :=
        h₂.mono (Set.inter_subset_inter_left _ Set.subset_union_right)
      simp [t.card_patch_apply_of_inter_nonempty h₁₂]
  · rw [t.card_patch_apply_of_inter_nonempty h₁]
    rcases Set.eq_empty_or_nonempty (s₂ ∩ pt) with h₂ | h₂
    · rw [t.card_patch_apply_of_inter_eq_empty h₂]
      have h₁₂ : ((s₁ ∪ s₂) ∩ pt).Nonempty :=
        h₁.mono (Set.inter_subset_inter_left _ Set.subset_union_left)
      simp [t.card_patch_apply_of_inter_nonempty h₁₂]
    · rw [t.card_patch_apply_of_inter_nonempty h₂]
      have h₁₂ : ((s₁ ∪ s₂) ∩ pt).Nonempty :=
        h₁.mono (Set.inter_subset_inter_left _ Set.subset_union_left)
      simp [t.card_patch_apply_of_inter_nonempty h₁₂]
end DiscreteTiling.TileSet
