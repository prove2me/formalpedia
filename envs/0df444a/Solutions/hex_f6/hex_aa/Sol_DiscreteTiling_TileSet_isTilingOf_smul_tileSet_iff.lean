-- Prove2me | solution 1 for DiscreteTiling.TileSet.isTilingOf_smul_tileSet_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T06:22:37.412129+00:00
-- url     : https://prove2.me/submissions/414ffa82-9d54-4a36-9799-9d3260674a4c

module
public import Definitions.hex_e5.hex_57.Def_AM_Mathlib_Combinatorics_Tiling_Function_Disjoint
public import Definitions.hex_92.hex_b8.Def_AM_Mathlib_Combinatorics_Tiling_Function_Union
public import Definitions.hex_71.hex_c7.Def_AM_Mathlib_Combinatorics_Tiling_Function_Tiling
public import Theorems.hex_d1.hex_2f.Thm_DiscreteTiling_TileSetFunction_smul_iff
public import Theorems.hex_bb.hex_96.Thm_DiscreteTiling_VarTileSetFunction_smul_iff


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
theorem _root_.solution {s : Set X} {t : TileSet ps ιₜ} {g : G} :
    (g • t).IsTilingOf s ↔ t.IsTilingOf (g⁻¹ • s) := by
  nth_rewrite 2 [← one_smul G t]
  rw [← inv_mul_cancel g, mul_smul, VarTileSetFunction.smul_iff]
  exact Subgroup.mem_top _
end DiscreteTiling.TileSet
