-- Prove2me | solution 2 for DiscreteTiling.TileSet.mem_smul_symmetryGroup_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:50:46.644489+00:00
-- url     : https://prove2.me/submissions/0e9b1a85-9582-45ae-aec8-3b7f1f234614

module
public import Definitions.hex_e5.hex_57.Def_AM_Mathlib_Combinatorics_Tiling_Function_Disjoint
public import Definitions.hex_92.hex_b8.Def_AM_Mathlib_Combinatorics_Tiling_Function_Union
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.SetTheory.Cardinal.Finite
public import Definitions.hex_45.hex_57.Def_AM_Mathlib_Combinatorics_Tiling_Isohedral
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open DiscreteTiling
open Function
open scoped Cardinal Pointwise
variable {G X ιₚ ιₜ : Type*} [Group G] [MulAction G X] {ps : Protoset G X ιₚ}
open DiscreteTiling.TileSet
theorem solution {t : TileSet ps ιₜ} {g : t.symmetryGroup}
    {pt : (t : Set (PlacedTile ps))} {x : X} :
    x ∈ ((g • pt : (t : Set (PlacedTile ps))) : PlacedTile ps) ↔ x ∈ g • (pt : PlacedTile ps) := by 
  exact Iff.rfl
